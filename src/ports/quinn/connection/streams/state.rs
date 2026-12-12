// [port, seeded] quinn-proto `src/connection/streams/state.rs` at the pin (third_party/quinn.lock), by scripts/port_seed_quinn.py.
use std::{
    collections::{VecDeque, hash_map},
    convert::TryFrom,
    mem,
};

use crate::ports::quinn::shims::bytes::BufMut;
use crate::ports::quinn::shims::FxHashMap;

use super::{
    PendingStreamsQueue, Recv, Retransmits, Send, SendState, ShouldTransmit, StreamEvent,
    StreamHalf, ThinRetransmits,
};
use crate::ports::quinn::{
    Dir, MAX_STREAM_COUNT, Side, StreamId, TransportError, VarInt,
    coding::BufMutExt,
    connection::stats::FrameStats,
    frame::{self, FrameStruct, StreamMetaVec},
    transport_parameters::TransportParameters,
};
use super::recv::RecvState;
use crate::ports::quinn::support_specs::{
    axiom_stream_id_key_model, axiom_varint_bound, lemma_map_sum_insert, lemma_map_sum_remove, lemma_map_sum_zero,
    map_sum, te_code, varint_bound, vi,
};
use crate::ports::raftrs::shims::group_get_mut;
use crate::ports::quinn::connection::assembler::{asm_read, lemma_asm_read_le_end, max_payload, bytes_agree};
use crate::ports::quinn::{dir_at, lemma_spec_new_fields, lemma_stream_id_of_fields};
// [port, Q3] the spec and its ghost log, for the coupling (docs/ghost-log/quinn/coupling.md)
use crate::protocol::Quic::types as qt;
use crate::protocol::Quic::endpoint as qe;
use crate::protocol::Quic::ghost_log as ql;
use crate::protocol::Quic::compose as qcomp; // [port, Q4c] the run theorem
use super::couple;

use vstd::prelude::*;

verus! {


broadcast use {crate::protocol::ghost_log_handle::GLog::lemma_spec_of_from, axiom_varint_bound, axiom_stream_id_key_model, crate::ports::quinn::support_specs::axiom_stream_id_concrete_eq, crate::ports::raftrs::shims::group_get_mut, crate::ports::hash_wf::group_hash_wf, lemma_asm_read_le_end,
    crate::ports::quinn::frame::lemma_reset_stream_id, crate::ports::quinn::frame::lemma_reset_stream_final,
    vstd::std_specs::hash::group_hash_axioms,
    crate::ports::quinn::support_specs::lemma_insert_existing_dom, crate::ports::quinn::support_specs::lemma_insert_same,
    crate::ports::quinn::support_specs::lemma_remove_absent, crate::ports::quinn::support_specs::axiom_byte_vec_len,
    crate::ports::quinn::support_specs::lemma_unref_head_in_set, Seq::to_set_ensures, crate::ports::hash_wf::group_tables_wf}; // group_tables_wf: [trusted, Verus 0.2026.12] see ports/hash_wf.rs

/// Wrapper around `Recv` that facilitates reusing `Recv` instances
#[derive(Debug)]
pub(super) enum StreamRecv {
    /// A `Recv` that is ready to be opened
    Free(Box<Recv>),
    /// A `Recv` that has been opened
    Open(Box<Recv>),
}

impl StreamRecv {
    /// [port, Q2] The `Recv` inside, whichever the variant.
    pub(super) open spec fn inner(&self) -> Recv {
        match *self {
            StreamRecv::Free(r) => *r,
            StreamRecv::Open(r) => *r,
        }
    }

    /// Returns a reference to the inner `Recv` if the stream is open
    pub(super) fn as_open_recv(&self) -> (r: Option<&Recv>)
        ensures (r is Some) == (*self is Open), r matches Some(x) ==> *x == self.inner(),
    {
        match self {
            Self::Open(r) => Some(r),
            _ => None,
        }
    }

    // Returns a mutable reference to the inner `Recv` if the stream is open
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub(super) fn as_open_recv_mut(&mut self) -> (r: Option<&mut Recv>)
        ensures
            (r is Some) == (*old(self) is Open),
            r matches Some(x) ==> *x == old(self).inner() && *final(self) is Open && final(self).inner() == *final(x),
            r is None ==> *final(self) == *old(self),
    {
        match self {
            Self::Open(r) => Some(r),
            _ => None,
        }
    }

    // Returns the inner `Recv`
    pub(super) fn into_inner(self) -> (r: Box<Recv>)
        ensures *r == self.inner(),
    {
        match self {
            Self::Free(r) | Self::Open(r) => r,
        }
    }

    // Reinitialize the stream so the inner `Recv` can be reused
    pub(super) fn free(self, initial_max_data: u64) -> (r: Self)
        requires self is Open,
        ensures r is Free, r.inner().fresh(initial_max_data), r.inner().wf(),
    {
        match self {
            Self::Free(_) => unreachable!("Self::Free on reinit()"),
            Self::Open(mut recv) => {
                recv.reinit(initial_max_data);
                Self::Free(recv)
            }
        }
    }
}

#[allow(unreachable_pub)] // fuzzing only
pub struct StreamsState {
    pub(super) side: Side,
    // Set of streams that are currently open, or could be immediately opened by the peer
    pub(super) send: FxHashMap<StreamId, Option<Box<Send>>>,
    pub(super) recv: FxHashMap<StreamId, Option<StreamRecv>>,
    pub(super) free_recv: Vec<StreamRecv>,
    pub(super) next: [u64; 2],
    /// Maximum number of locally-initiated streams that may be opened over the lifetime of the
    /// connection so far, per direction
    pub(super) max: [u64; 2],
    /// Maximum number of remotely-initiated streams that may be opened over the lifetime of the
    /// connection so far, per direction
    pub(super) max_remote: [u64; 2],
    /// Value of `max_remote` most recently transmitted to the peer in a `MAX_STREAMS` frame
    pub(super) sent_max_remote: [u64; 2], // [port, NT5]
    /// Number of streams that we've given the peer permission to open and which aren't fully closed
    pub(super) allocated_remote_count: [u64; 2],
    /// Size of the desired stream flow control window. May be smaller than `allocated_remote_count`
    /// due to `set_max_concurrent` calls.
    pub(super) max_concurrent_remote_count: [u64; 2], // [port, NT5]
    /// Whether `max_concurrent_remote_count` has ever changed
    pub(super) flow_control_adjusted: bool, // [port, NT5]
    /// Lowest remotely-initiated stream index that haven't actually been opened by the peer
    pub(super) next_remote: [u64; 2],
    /// Whether the remote endpoint has opened any streams the application doesn't know about yet,
    /// per directionality
    pub(super) opened: [bool; 2], // [port, NT5]
    // Next to report to the application, once opened
    pub(super) next_reported_remote: [u64; 2],
    /// Number of outbound streams
    ///
    /// This differs from `self.send.len()` in that it does not include streams that the peer is
    /// permitted to open but which have not yet been opened.
    pub(super) send_streams: usize,
    /// Streams with outgoing data queued, sorted by priority
    pub(super) pending: PendingStreamsQueue,

    pub(super) events: VecDeque<StreamEvent>, // [port, NT5]
    /// Streams blocked on connection-level flow control or stream window space
    ///
    /// Streams are only added to this list when a write fails.
    pub(super) connection_blocked: Vec<StreamId>,
    /// Connection-level flow control budget dictated by the peer
    pub(super) max_data: u64,
    /// The initial receive window
    pub(super) receive_window: u64, // [port, NT5]
    /// Limit on incoming data, which is transmitted through `MAX_DATA` frames
    pub(super) local_max_data: u64, // [port, NT5]
    /// The last value of `MAX_DATA` which had been queued for transmission in
    /// an outgoing `MAX_DATA` frame
    pub(super) sent_max_data: VarInt, // [port, NT5]
    /// Sum of current offsets of all send streams.
    pub(super) data_sent: u64,
    /// Sum of end offsets of all receive streams. Includes gaps, so it's an upper bound.
    pub(super) data_recvd: u64, // [port, NT5]
    /// Total quantity of outgoing data retained in send buffers, including acknowledged data
    pub(super) buffered_data: u64,
    /// Configured upper bound for `buffered_data`.
    ///
    /// Note this may be less than `buffered_data` if the user has set a new value.
    pub(super) send_window: u64,
    /// Configured upper bound for how much unacked data the peer can send us per stream
    pub(super) stream_receive_window: u64,

    // Pertinent state from the TransportParameters supplied by the peer
    pub(super) initial_max_stream_data_uni: VarInt, // [port, NT5]
    pub(super) initial_max_stream_data_bidi_local: VarInt, // [port, NT5]
    pub(super) initial_max_stream_data_bidi_remote: VarInt, // [port, NT5]

    /// The shrink to be applied to local_max_data when receive_window is shrunk
    pub(super) receive_window_shrink_debt: u64, // [port, NT5]
    /// Whether the locally-initiated stream limit has been hit, per direction
    pub(super) streams_blocked: [bool; 2],
    /// Value of `max_data` for which a `DATA_BLOCKED` frame was most recently queued
    ///
    /// A new frame is only queued once the peer has raised the limit.
    pub(super) data_blocked_limit: Option<u64>,

    // [port, Q3, ghost] the coupling (docs/ghost-log/quinn/coupling.md §1): the spec endpoint, the one the log replays
    // from, the log, the spec constants, and whether the coupling has started (at `set_params`); erased
    pub(super) glog: Tracked<crate::protocol::ghost_log_handle::GLog<ql::QuicP>>, // [Q8-1] the log behind its handle; its start state and constants are the coupling's `g0` and `c`
    pub(super) gon: Ghost<bool>,
    // [Q8-2] the I/O records: the frames written through the send interfaces, and the frames handed to the receive
    // entry points (histories: they only grow)
    pub(super) gsent: Tracked<crate::protocol::ghost_log_io::IoRec<qt::Frame>>, // [A24] an I/O record: extended by the six `send_*` wrappers only
    pub(super) grecvd: Tracked<crate::protocol::ghost_log_io::IoRec<qt::Frame>>, // [A24] an I/O record: extended by `couple::glog_rec` only, at the receive entry points
}

/// [port, Q2] `MAX_STREAM_COUNT` (2^60: a stream id is a `VarInt`), as a literal for the solver.
pub open spec fn stream_count_bound() -> u64 {
    0x1000_0000_0000_0000
}

/// [port, Q2] Whether `zero_rtt_rejected`'s loop over `Dir::iter()` (`Bi`, then `Uni`) has handled direction `d` after
/// `k` iterations.
pub open spec fn processed(d: Dir, k: int) -> bool {
    (d == Dir::Bi && k >= 1) || (d == Dir::Uni && k >= 2)
}

/// [port, Q2] The other side.
pub open spec fn peer_of(side: Side) -> Side {
    match side {
        Side::Client => Side::Server,
        Side::Server => Side::Client,
    }
}

/// [port, Q2] How many of `peer`'s streams of direction `d` with an index below `n` are in `u` (the open ones, P1).
pub open spec fn open_count(u: Set<StreamId>, peer: Side, d: Dir, n: nat) -> nat
    decreases n,
{
    if n == 0 {
        0
    } else {
        open_count(u, peer, d, (n - 1) as nat)
            + if u.contains(StreamId::spec_new(peer, d, (n - 1) as u64)) { 1nat } else { 0nat }
    }
}

pub(super) proof fn lemma_count_le(u: Set<StreamId>, peer: Side, d: Dir, n: nat)
    ensures open_count(u, peer, d, n) <= n,
    decreases n,
{
    if n > 0 {
        lemma_count_le(u, peer, d, (n - 1) as nat);
    }
}

/// Two sets that agree on `peer`'s direction-`d` ids below `n` give the same count.
pub(super) proof fn lemma_count_frame(u: Set<StreamId>, v: Set<StreamId>, peer: Side, d: Dir, n: nat)
    requires
        n <= stream_count_bound(),
        forall|i: u64| (i as nat) < n ==> (u.contains(#[trigger] StreamId::spec_new(peer, d, i))
            == v.contains(StreamId::spec_new(peer, d, i))),
    ensures open_count(u, peer, d, n) == open_count(v, peer, d, n),
    decreases n,
{
    if n > 0 {
        lemma_count_frame(u, v, peer, d, (n - 1) as nat);
        assert(u.contains(StreamId::spec_new(peer, d, (n - 1) as u64))
            == v.contains(StreamId::spec_new(peer, d, (n - 1) as u64)));
    }
}

/// Inserting `x` adds one exactly when `x` is new and one of `peer`'s direction-`d` ids below `n`.
pub(super) proof fn lemma_count_insert(u: Set<StreamId>, x: StreamId, peer: Side, d: Dir, n: nat)
    requires n <= stream_count_bound(),
    ensures
        open_count(u.insert(x), peer, d, n) == open_count(u, peer, d, n) + if !u.contains(x)
            && x.spec_initiator() == peer && x.spec_dir() == d && (x.spec_index() as nat) < n { 1nat } else { 0nat },
    decreases n,
{
    if n > 0 {
        lemma_count_insert(u, x, peer, d, (n - 1) as nat);
        let y = StreamId::spec_new(peer, d, (n - 1) as u64);
        lemma_spec_new_fields(peer, d, (n - 1) as u64);
        lemma_stream_id_of_fields(x);
        assert(u.insert(x).contains(y) == (u.contains(y) || y == x));
    }
}

/// Extending `n` to `m` with every index in between present in `v`, `v` agreeing with `u` below `n`.
pub(super) proof fn lemma_count_extend(u: Set<StreamId>, v: Set<StreamId>, peer: Side, d: Dir, n: nat, m: nat)
    requires
        n <= m, m <= stream_count_bound(),
        forall|i: u64| (i as nat) < n ==> (u.contains(#[trigger] StreamId::spec_new(peer, d, i))
            == v.contains(StreamId::spec_new(peer, d, i))),
        forall|i: u64| n <= (i as nat) < m ==> v.contains(#[trigger] StreamId::spec_new(peer, d, i)),
    ensures open_count(v, peer, d, m) == open_count(u, peer, d, n) + (m - n),
    decreases m,
{
    if m == n {
        lemma_count_frame(u, v, peer, d, n);
    } else {
        lemma_count_extend(u, v, peer, d, n, (m - 1) as nat);
        assert(v.contains(StreamId::spec_new(peer, d, (m - 1) as u64)));
    }
}

/// [port, Q2] What a send part still buffers, counted toward `buffered_data` (a reset one was accounted for when it
/// was reset).
pub(super) open spec fn buffered_of(v: Option<Box<Send>>) -> nat {
    match v {
        Some(s) => if s.state == SendState::ResetSent { 0 } else { s.pending.spec_buffered() },
        None => 0,
    }
}

pub(super) open spec fn buffered_fn() -> spec_fn(Option<Box<Send>>) -> nat {
    |v: Option<Box<Send>>| buffered_of(v)
}

/// [port, Q2] `wf` and `counted` unfolded, for the handles (`streams/mod.rs`) and `Chunks` (`recv.rs`).
pub(super) broadcast proof fn lemma_wf_def(s: StreamsState)
    ensures #[trigger] s.wf() == s.wf_open(),
{
}

pub(super) broadcast proof fn lemma_counted_def(s: StreamsState, id: StreamId)
    ensures #[trigger] s.counted(id) == s.counted_open(id),
{
}

pub(super) broadcast proof fn lemma_send_accessors_def(s: StreamsState)
    ensures
        #![trigger s.spec_max_data()] #![trigger s.spec_data_sent()] #![trigger s.spec_send_window()]
        #![trigger s.spec_buffered_data()] #![trigger s.spec_window()]
        s.spec_max_data() == s.max_data && s.spec_data_sent() == s.data_sent && s.spec_send_window() == s.send_window
            && s.spec_buffered_data() == s.buffered_data && s.spec_window() == s.stream_receive_window,
{
}

pub(super) broadcast proof fn lemma_queue_ok_def(s: StreamsState)
    ensures #[trigger] s.queue_ok() == (s.sent_max_remote[0] <= s.max_remote[0] && s.sent_max_remote[1] <= s.max_remote[1]),
{
}

/// [port, Q2] A stream's receive part is consistent and its announced credit fits window `w`.
pub(super) open spec fn slot_ok(sr: StreamRecv, w: u64) -> bool {
    sr.inner().wf() && sr.inner().window_ok(w)
}

impl StreamsState {
    /// [port, Q2] The state's invariant, receive side: every stream's receive part is consistent; the window is a
    /// `VarInt`; the connection has consumed no more credit than its limit, and announced no more than its limit.
    pub closed spec fn wf(&self) -> bool {
        self.wf_open()
    }

    /// [StateMatch] The spec endpoint: the replay of the ghost log from the state it starts at. It was a ghost field
    /// kept beside the log (`g`), assigned at every step; the coupling had it equal to this.
    pub(super) open spec fn g(&self) -> qe::Endpoint {
        crate::protocol::Quic::ghost_log::replay(self.glog@.start(), self.glog@@)
    }

    /// [port, Q3] The coupling (coupling.md §1): started; the log is a run of spec steps from a fresh endpoint and
    /// replays to `g`; while the connection is open, the code's fields read as `g` (`couple::rel`).
    pub closed spec fn coupled(&self) -> bool {
        self.coupled_open()
    }

    pub(super) open spec fn coupled_open(&self) -> bool {
        &&& couple::coupled_ghost(self.gon@, self.glog@.start(), self.glog@.consts(), self.glog@@, self.g())
        // [StateMatch] while the connection is open, the view is the replay (`couple::ep_view`), with the ties
        // (`replay_fields_inv`) and the code's own invariant; `couple::lemma_rel_format`: this is `couple::rel`,
        // which the proofs work with (`lemma_coupled_parts`, `lemma_coupled_intro`, `lemma_log_recv` convert)
        &&& self.g().closed is None ==> couple::state_match(*self, self.recv@, self.local_max_data as nat, self.g(), self.glog@.consts())
        &&& couple::io_rec(self.glog@@, self.gsent@@, self.grecvd@@) // [Q8-2] IOMatch: the records are the log's sends and receipts
    }

    /// [port, Q3] Coupled, and the connection open (no stream-layer error yet).
    pub closed spec fn coupled_live(&self) -> bool {
        self.coupled() && self.g().closed is None
    }

    /// [Q10, query] The streams of a direction the peer has opened, in the replay.
    pub closed spec fn peer_opened(&self, d: Dir) -> nat {
        if d == Dir::Bi { self.g().rx_rb.len() } else { self.g().rx_ru.len() }
    }

    /// [Q10, query] The connection-level send credit left, in the replay: the peer's MAX_DATA less the bytes written
    /// on all streams.
    pub closed spec fn conn_credit_left(&self) -> int {
        self.g().peer_max_data - couple::out_total(self.g())
    }

    /// [Q10] The two projections, read off the code (`couple::lemma_rel_counters`).
    pub(super) proof fn lemma_queries(s: StreamsState)
        requires s.coupled_live(),
        ensures
            s.peer_opened(Dir::Bi) == s.next_remote[0], s.peer_opened(Dir::Uni) == s.next_remote[1],
            s.conn_credit_left() == s.max_data - s.data_sent,
    {
        Self::lemma_coupled_parts(s);
        couple::lemma_rel_counters(s, s.g(), s.glog@.consts());
    }

    /// [port, Q3] The connection error the spec closed with, if any.
    pub closed spec fn conn_err(&self) -> Option<qt::Error> {
        self.g().closed
    }

    /// [port, Q3] IOMatch for a frame handed in: the log is `o`'s with one more reception step, consuming `f`, to the
    /// spec endpoint now held.
    pub closed spec fn logged_recv(&self, o: &Self, f: qt::Frame) -> bool {
        &&& self.glog@@ == o.glog@@ + ql::rec_entries(couple::recv_rec(f, self.g()))
        &&& crate::protocol::ghost_log_io::sent_same(o.gsent@@, self.gsent@@) // [A24] IOMatch at the step: nothing written,
        &&& crate::protocol::ghost_log_io::recvd_gains(o.grecvd@@, self.grecvd@@, seq![f]) // the frame handed in
        // [contract-framework 8.6] against the log, equal: the receive record's gain is what the logged segment consumes
        &&& crate::protocol::ghost_log_io::recvd_equal(o.grecvd@@, self.grecvd@@, crate::protocol::ghost_log_io::as_is::<qt::Frame>(), couple::recv_seq(couple::recv_rec(f, self.g())))
    }

    /// [port, Q3] Premise D10 (coupling.md §6): a peer stream a frame names lies below the MAX_STREAMS we advertised
    /// (the code checks the internal limit `max_remote`, which runs ahead of it).
    pub closed spec fn peer_id_ok(&self, id: StreamId) -> bool {
        id.spec_initiator() != self.side ==> id.spec_index() < self.sent_max_remote[id.spec_dir() as int]
    }

    /// [port, Q3] Host contract for STOP_SENDING: `Connection` rejects one for a receive-only stream (the peer's
    /// unidirectional) and for an unopened local one before it calls the core.
    pub closed spec fn stop_sending_checked(&self, id: StreamId) -> bool {
        &&& !(id.spec_initiator() != self.side && id.spec_dir() == Dir::Uni)
        &&& !(id.spec_initiator() == self.side && id.spec_index() >= self.next[id.spec_dir() as int])
    }

    /// [port, Q3] Premise D1 (coupling.md §6): data or a final size reaching `end` on stream `x` stays within the
    /// MAX_DATA we advertised (the code checks the internal limit `local_max_data`, which runs ahead of it).
    pub closed spec fn peer_credit_ok(&self, x: qt::Sid, end: nat) -> bool {
        let s1 = qe::open_remote(self.glog@.consts(), self.g(), x);
        let r = qe::rx_of(s1, x);
        let grow = if end > r.hw { (end - r.hw) as nat } else { 0nat };
        qe::recv_total(s1) + grow <= s1.max_data
    }

    /// [port, Q3] Departure D5, masked (coupling.md §6): a STREAM frame on a stream in "Reset Recvd" (not yet freed)
    /// that the spec rejects (data past the final size, a changed final size, or past the credit); the code drops
    /// such frames unchecked.
    pub closed spec fn d5_masked(&self, x: qt::Sid, end: nat, fin: bool) -> bool {
        let gm = qe::open_remote(self.glog@.consts(), self.g(), x);
        let r = qe::rx_of(gm, x);
        r.reset && !r.freed && qe::data_error(gm, x, end, fin) is Some
    }

    /// [port, Q3] IOMatch for a frame handed in after which the code freed the stream's receive state: the reception
    /// step, then the spec's `Free`.
    pub closed spec fn logged_recv_free(&self, o: &Self, f: qt::Frame, x: qt::Sid) -> bool {
        let g1 = couple::recv_post(o.glog@.consts(), o.g(), f);
        &&& self.glog@@ == o.glog@@ + ql::rec_entries(couple::recv_rec(f, g1))
            + ql::rec_entries(couple::app_rec(qe::Step::Free { id: x }, self.g()))
        &&& crate::protocol::ghost_log_io::sent_same(o.gsent@@, self.gsent@@) // [A24] IOMatch at the step: nothing written,
        &&& crate::protocol::ghost_log_io::recvd_gains(o.grecvd@@, self.grecvd@@, seq![f]) // the frame handed in
        // [contract-framework 8.6] against the log, equal: the gain is what the reception segment consumes (`Free` consumes none)
        &&& crate::protocol::ghost_log_io::recvd_equal(o.grecvd@@, self.grecvd@@, crate::protocol::ghost_log_io::as_is::<qt::Frame>(), couple::recv_seq(couple::recv_rec(f, g1)))
    }

    /// [port, Q3] The log is a run of spec steps that ends with the connection open, so the spec's `Close` (the
    /// endpoint closing on its own account, INTERNAL_ERROR) may follow (`lemma_close_ok`).
    pub closed spec fn close_ok(&self) -> bool {
        couple::coupled_ghost(self.gon@, self.glog@.start(), self.glog@.consts(), self.glog@@, self.g()) && self.g().closed is None
    }

    /// [port, Q3] What `close_ok` gives: the log with the `Close` step appended is a run of spec steps.
    pub(super) proof fn lemma_close_ok(s: StreamsState)
        requires s.close_ok(),
        ensures ({
            let post = qe::close(s.g(), qt::Error::Internal);
            couple::coupled_ghost(true, s.glog@.start(), s.glog@.consts(), s.glog@@ + ql::rec_entries(couple::app_rec(qe::Step::Close, post)), post)
        }),
    {
        reveal(couple::coupled_ghost);
        couple::lemma_log_app(s.glog@.start(), s.glog@.consts(), s.glog@@, s.g(), qe::Step::Close, qe::close(s.g(), qt::Error::Internal));
    }

    /// [port, Q3] IOMatch for an application call: the log is `o`'s with one more application step, to the spec
    /// endpoint now held.
    /// [port, Q3, premise D14] The peer never changes the bytes at an offset (RFC 9000 §2.2): a STREAM frame agrees
    /// with what its stream (as the frame opens it) already received.
    pub closed spec fn peer_bytes_ok(&self, frame: frame::Stream) -> bool {
        let x = couple::sid(frame.id);
        bytes_agree(frame.offset as nat, frame.data@, qe::rx_of(qe::open_remote(self.glog@.consts(), self.g(), x), x).data)
    }

    /// [port, Q3, premise D20 on the host] The host's emission queues hold only frames the core queued or wrote.
    pub closed spec fn queues_ok(&self, pending: &Retransmits) -> bool {
        couple::queued_ok(self.g(), pending)
    }

    /// [port, Q3, premise D21, scope] The internal stream limits are within 2^60, the most a MAX_STREAMS frame may
    /// carry: the peer has opened fewer than about 2^60 streams of a kind (unreachable in practice).
    pub closed spec fn stream_counts_ok(&self) -> bool {
        self.max_remote[0] <= stream_count_bound() && self.max_remote[1] <= stream_count_bound()
    }

    /// [port, Q3] IOMatch for emission: the log grew by records that consume no frame, and the bytes appended to the
    /// buffer (`b0` to `b1`) begin with the encodings of the frames they send, in order (`couple::wire_of`).
    pub closed spec fn logged_emits_io(&self, o: &Self, b0: Seq<u8>, b1: Seq<u8>) -> bool {
        exists|rs: Seq<ql::Rec>, ws: Seq<(qt::Frame, Seq<u8>)>|
            #![trigger ql::grows_by(o.glog@@, self.glog@@, rs), couple::wframes(ws)]
            ql::grows_by(o.glog@@, self.glog@@, rs) && ql::no_recv(rs)
            && ql::rec_sends(rs) == couple::wframes(ws) && couple::wires_ok(ws)
            && (b0 + couple::wcat(ws)).is_prefix_of(b1)
            // [A24] IOMatch at the step: the send record gained the frames written, the receive record nothing
            && crate::protocol::ghost_log_io::sent_gains(o.gsent@@, self.gsent@@, couple::wframes(ws)) && crate::protocol::ghost_log_io::recvd_same(o.grecvd@@, self.grecvd@@)
            // [contract-framework 8.6] against the log, equal: the send record's gain is the frames the new records send
            && crate::protocol::ghost_log_io::sent_equal(o.gsent@@, self.gsent@@, crate::protocol::ghost_log_io::as_is::<qt::Frame>(), ql::rec_sends(rs))
    }

    pub closed spec fn logged_app(&self, o: &Self, step: qe::Step) -> bool {
        &&& self.glog@@ == o.glog@@ + ql::rec_entries(couple::app_rec(step, self.g()))
        &&& crate::protocol::ghost_log_io::sent_same(o.gsent@@, self.gsent@@) && crate::protocol::ghost_log_io::recvd_same(o.grecvd@@, self.grecvd@@) // [A24] no I/O
    }

    /// [Q8-2] The I/O records: the frames written for the host, and the frames it handed in.
    pub closed spec fn sent_rec(&self) -> Seq<qt::Frame> { self.gsent@@ }
    pub closed spec fn recvd_rec(&self) -> Seq<qt::Frame> { self.grecvd@@ }

    /// [Q8-6] What the coupling certifies, for the run model (`exec_bridge.rs`): the log refines from the fresh
    /// endpoint it started at, and the two I/O records are the log's sends and receipts.
    pub(super) proof fn lemma_exec_cert(&self)
        requires self.coupled(),
        ensures
            ql::log_inv(self.spec_gc(), self.spec_g0(), self.spec_glog()), ql::fresh_endpoint(self.spec_g0()),
            couple::io_rec(self.spec_glog(), self.sent_rec(), self.recvd_rec()),
    {
        reveal(couple::coupled_ghost);
    }

    /// [port, Q3] `coupled_live`'s parts, for the handles (`streams/mod.rs`).
    pub(super) proof fn lemma_coupled_parts(s: StreamsState)
        requires s.coupled_live(),
        ensures
            couple::rel(s, s.g(), s.glog@.consts()), couple::coupled_ghost(true, s.glog@.start(), s.glog@.consts(), s.glog@@, s.g()), s.gon@,
            s.g().closed is None, couple::io_rec(s.glog@@, s.gsent@@, s.grecvd@@),
    {
        reveal(couple::coupled_ghost);
        couple::lemma_rel_format(s, s.recv@, s.local_max_data as nat, s.g(), s.glog@.consts());
    }

    /// [port, Q3] The ghost fields are `o`'s (open, for the forall lemmas below).
    pub(super) open spec fn ghost_eq(&self, o: StreamsState) -> bool {
        self.g() == o.g() && self.glog == o.glog && self.gon == o.gon && self.gsent == o.gsent && self.grecvd == o.grecvd
    }

    /// [port, Q3] Before a `?` that changes no view: every such state is coupled (the `?` exit's state is one).
    pub(super) proof fn lemma_live_same_forall(s0: StreamsState)
        requires s0.coupled_live(),
        ensures forall|s2: StreamsState| s2.ghost_eq(s0) && couple::conn_same(s0, s2) && s2.data_sent == s0.data_sent
            && s2.recv@ == s0.recv@ && s2.send@ == s0.send@ ==> #[trigger] s2.coupled_live(),
    {
        broadcast use couple::lemma_rel_format; // [StateMatch] `coupled` in the format <==> `rel`
        Self::lemma_coupled_parts(s0);
        couple::lemma_rel_same_forall(s0, s0.g(), s0.glog@.consts());
        reveal(couple::coupled_ghost);
        // [StateMatch] the helper gives `rel` (its trigger); `coupled_live` states the format
        assert forall|s2: StreamsState| s2.ghost_eq(s0) && couple::conn_same(s0, s2) && s2.data_sent == s0.data_sent
                && s2.recv@ == s0.recv@ && s2.send@ == s0.send@
            implies #[trigger] s2.coupled_live() by {
            assert(couple::rel(s2, s0.g(), s0.glog@.consts()));
        }
    }

    /// [port, Q3] Before a `?` whose error leaves `id`'s send slot holding `v`, a part that reads as the spec's: every
    /// such state is coupled.
    pub(super) proof fn lemma_live_tx_forall(s0: StreamsState, id: StreamId, v: Option<Box<Send>>)
        requires s0.coupled_live(), s0.wf(), s0.send@.contains_key(id),
            couple::tx_view_ok(Some(v), qe::tx_of(s0.g(), couple::sid(id)), couple::init_credit(s0, id)),
        ensures forall|s2: StreamsState| s2.ghost_eq(s0) && couple::conn_same(s0, s2) && s2.data_sent == s0.data_sent
            && s2.recv@ == s0.recv@ && s2.send@ == s0.send@.insert(id, v) ==> #[trigger] s2.coupled_live(),
    {
        broadcast use couple::lemma_rel_format; // [StateMatch] `coupled` in the format <==> `rel`
        Self::lemma_coupled_parts(s0);
        let g = s0.g();
        let x = couple::sid(id);
        couple::lemma_rel_tx_held(s0, g, s0.glog@.consts(), id);
        couple::lemma_with_tx_same(g, x);
        couple::lemma_rel_tx_forall(s0, id, g, s0.glog@.consts(), v, qe::tx_of(g, x));
        reveal(couple::coupled_ghost);
        // [StateMatch] the helper gives `rel` (its trigger); `coupled_live` states the format
        assert forall|s2: StreamsState| s2.ghost_eq(s0) && couple::conn_same(s0, s2) && s2.data_sent == s0.data_sent
                && s2.recv@ == s0.recv@ && s2.send@ == s0.send@.insert(id, v)
            implies #[trigger] s2.coupled_live() by {
            assert(couple::rel(s2, qe::with_tx(s0.g(), couple::sid(id), qe::tx_of(s0.g(), couple::sid(id))), s0.glog@.consts()));
        }
    }

    /// [port, Q3] Before an exit that leaves `id`'s send slot reading as its spec part: every such state is coupled.
    pub(super) proof fn lemma_live_tx_view_forall(s0: StreamsState, id: StreamId)
        requires s0.coupled_live(), s0.wf(), s0.send@.contains_key(id),
        ensures forall|s2: StreamsState| s2.ghost_eq(s0) && couple::conn_same(s0, s2) && s2.data_sent == s0.data_sent
            && s2.recv@ == s0.recv@ && s2.send@.contains_key(id) && s2.send@ == s0.send@.insert(id, s2.send@[id])
            && couple::tx_view_ok(s2.send@.get(id), qe::tx_of(s0.g(), couple::sid(id)), couple::init_credit(s0, id))
            ==> #[trigger] s2.coupled_live(),
    {
        broadcast use couple::lemma_rel_format; // [StateMatch] `coupled` in the format <==> `rel`
        Self::lemma_coupled_parts(s0);
        couple::lemma_rel_tx_view_forall(s0, id, s0.g(), s0.glog@.consts());
        reveal(couple::coupled_ghost);
        // [StateMatch] the helper gives `rel` (its trigger); `coupled_live` states the format
        assert forall|s2: StreamsState| s2.ghost_eq(s0) && couple::conn_same(s0, s2) && s2.data_sent == s0.data_sent
                && s2.recv@ == s0.recv@ && s2.send@.contains_key(id) && s2.send@ == s0.send@.insert(id, s2.send@[id])
                && couple::tx_view_ok(s2.send@.get(id), qe::tx_of(s0.g(), couple::sid(id)), couple::init_credit(s0, id))
            implies #[trigger] s2.coupled_live() by {
            assert(couple::rel(s2, s0.g(), s0.glog@.consts()));
        }
    }

    /// [port, Q3] Before a `?` whose error leaves `id`'s receive slot reading as its spec part: every such state is
    /// coupled.
    pub(super) proof fn lemma_live_rx_forall(s0: StreamsState, id: StreamId)
        requires s0.coupled_live(), s0.wf(), s0.recv@.contains_key(id),
        ensures forall|s2: StreamsState| s2.ghost_eq(s0) && couple::conn_same(s0, s2) && s2.data_sent == s0.data_sent
            && s2.send@ == s0.send@ && s2.recv@.contains_key(id) && s2.recv@ == s0.recv@.insert(id, s2.recv@[id])
            && couple::rx_view_ok(s2.recv@.get(id), qe::rx_of(s0.g(), couple::sid(id)), s0.stream_receive_window)
            ==> #[trigger] s2.coupled_live(),
    {
        broadcast use couple::lemma_rel_format; // [StateMatch] `coupled` in the format <==> `rel`
        Self::lemma_coupled_parts(s0);
        couple::lemma_rel_rx_forall(s0, id, s0.g(), s0.glog@.consts());
        reveal(couple::coupled_ghost);
        // [StateMatch] the helper gives `rel` (its trigger); `coupled_live` states the format
        assert forall|s2: StreamsState| s2.ghost_eq(s0) && couple::conn_same(s0, s2) && s2.data_sent == s0.data_sent
                && s2.send@ == s0.send@ && s2.recv@.contains_key(id) && s2.recv@ == s0.recv@.insert(id, s2.recv@[id])
                && couple::rx_view_ok(s2.recv@.get(id), qe::rx_of(s0.g(), couple::sid(id)), s0.stream_receive_window)
            implies #[trigger] s2.coupled_live() by {
            assert(couple::rel(s2, s0.g(), s0.glog@.consts()));
        }
    }

    /// [port, Q3] `coupled` from its parts, for the handles.
    pub(super) proof fn lemma_coupled_intro(s: StreamsState)
        requires couple::coupled_ghost(s.gon@, s.glog@.start(), s.glog@.consts(), s.glog@@, s.g()),
            s.g().closed is None ==> couple::rel(s, s.g(), s.glog@.consts()),
            couple::io_rec(s.glog@@, s.gsent@@, s.grecvd@@),
        ensures s.coupled(), s.g().closed is None ==> s.coupled_live(),
    {
        couple::lemma_rel_format(s, s.recv@, s.local_max_data as nat, s.g(), s.glog@.consts());
    }

    /// [port, Q3] The ghost fields are `o`'s (a helper that closes no step).
    pub closed spec fn gsame(&self, o: &Self) -> bool {
        &&& self.glog == o.glog && self.gon == o.gon && self.gsent == o.gsent && self.grecvd == o.grecvd
        &&& crate::protocol::ghost_log_io::sent_same(o.gsent@@, self.gsent@@) && crate::protocol::ghost_log_io::recvd_same(o.grecvd@@, self.grecvd@@) // [A24] no I/O
    }

    /// [port, Q3] `insert_remote(id)`'s effect, from `self` to `s`: nothing, unless `id` is a peer stream at or above
    /// those opened and below the internal limit; then the peer's streams of its kind up to it exist, with fresh or
    /// recycled receive slots and empty send slots, and the free list lost some of its last elements.
    #[verifier::opaque]
    pub(super) open spec fn remote_opened_by(&self, s: StreamsState, id: StreamId) -> bool {
        let d = id.spec_dir();
        let peer = peer_of(self.side);
        &&& s == (StreamsState { recv: s.recv, send: s.send, free_recv: s.free_recv, next_remote: s.next_remote,
                opened: s.opened, ..*self })
        &&& if id.spec_initiator() == self.side || id.spec_index() >= self.max_remote[d as int]
                || id.spec_index() < self.next_remote[d as int] {
                s == *self
            } else {
                &&& s.next_remote[d as int] == id.spec_index() + 1
                &&& s.next_remote[1 - d as int] == self.next_remote[1 - d as int]
                &&& forall|x: StreamId| #[trigger] s.recv@.contains_key(x) <==> (self.recv@.contains_key(x)
                    || (x.spec_initiator() == peer && x.spec_dir() == d
                        && self.next_remote[d as int] <= x.spec_index() <= id.spec_index()))
                &&& forall|x: StreamId| #[trigger] s.send@.contains_key(x) <==> (self.send@.contains_key(x)
                    || (d == Dir::Bi && x.spec_initiator() == peer && x.spec_dir() == d
                        && self.next_remote[d as int] <= x.spec_index() <= id.spec_index()))
                &&& forall|x: StreamId| self.recv@.contains_key(x) ==> #[trigger] s.recv@[x] == self.recv@[x]
                &&& forall|x: StreamId| self.send@.contains_key(x) ==> #[trigger] s.send@[x] == self.send@[x]
                &&& forall|x: StreamId| #[trigger] s.send@.contains_key(x) && !self.send@.contains_key(x)
                    ==> s.send@[x] is None
                &&& forall|x: StreamId| #[trigger] s.recv@.contains_key(x) && !self.recv@.contains_key(x)
                    ==> s.recv@[x] is None || self.free_recv@.contains(s.recv@[x]->0)
            }
        &&& s.free_recv@.len() <= self.free_recv@.len()
        &&& forall|j: int| 0 <= j < s.free_recv@.len() ==> #[trigger] s.free_recv@[j] == self.free_recv@[j]
    }

    /// [port, Q3] Logs the reception step of `f` from `g` (proof of `log_inv` and `replay`); used at a handler's entry.
    pub(super) proof fn lemma_log_recv(s: StreamsState, f: qt::Frame)
        requires s.coupled_open(), s.g().closed is None,
        ensures ({
            let g1 = couple::recv_post(s.glog@.consts(), s.g(), f);
            let l1 = s.glog@@ + ql::rec_entries(couple::recv_rec(f, g1));
            &&& couple::coupled_ghost(true, s.glog@.start(), s.glog@.consts(), l1, g1)
            &&& qe::endpoint_step(s.glog@.consts(), s.g(), g1, Some(f), None, qe::Step::Recv)
            &&& s.gon@ && couple::rel(s, s.g(), s.glog@.consts())
        }),
    {
        reveal(couple::coupled_ghost);
        couple::lemma_rel_format(s, s.recv@, s.local_max_data as nat, s.g(), s.glog@.consts());
        reveal(couple::recv_post);
        let g1 = couple::recv_post(s.glog@.consts(), s.g(), f);
        assert(qe::endpoint_step(s.glog@.consts(), s.g(), g1, Some(f), None, qe::Step::Recv));
        ql::lemma_push(s.glog@.consts(), s.glog@.start(), s.glog@@, couple::recv_rec(f, g1));
    }

    /// [port, Q3] The state `new` leaves, before the coupling starts.
    pub closed spec fn pristine_off(&self) -> bool {
        couple::pristine(*self) && !self.gon@
    }

    /// [port, Q3] The ghost log and the spec endpoint, for the host's contracts.
    pub closed spec fn spec_glog(&self) -> Seq<ql::Entry> {
        self.glog@@
    }

    /// [port, Q4c] The coupling's starting endpoint and constants (for the run theorem).
    pub closed spec fn spec_g0(&self) -> qe::Endpoint {
        self.glog@.start()
    }

    pub closed spec fn spec_gc(&self) -> qe::Config {
        self.glog@.consts()
    }

    pub closed spec fn spec_g(&self) -> qe::Endpoint {
        self.g()
    }

    /// [port, Q2] `wf`'s definition, for the handles and `Chunks` (`lemma_wf_def`).
    pub(super) open spec fn wf_open(&self) -> bool {
        &&& self.wf_recv()
        &&& self.counts_dir(Dir::Bi, self.ids()) && self.counts_dir(Dir::Uni, self.ids())
        &&& self.ids_ok()
        &&& self.wf_send(self.send@.dom())
        // the tables are well formed (Verus 0.2026.12: the table operations are specified for well-formed tables)
        &&& vstd::std_specs::hash::hash_map_wf(&self.send) && vstd::std_specs::hash::hash_map_wf(&self.recv)
    }

    /// [port, Q2] The send parts counted by `send_streams`: our own streams, and the peer's bidirectional streams the
    /// application has accepted.
    pub closed spec fn counted(&self, id: StreamId) -> bool {
        self.counted_open(id)
    }

    pub(super) open spec fn counted_open(&self, id: StreamId) -> bool {
        id.spec_initiator() == self.side
            || (id.spec_dir() == Dir::Bi && id.spec_index() < self.next_reported_remote[Dir::Bi as int])
    }

    /// How many of the ids in `u` are counted.
    pub(super) open spec fn send_count(&self, u: Set<StreamId>) -> nat {
        open_count(u, self.side, Dir::Bi, self.next[Dir::Bi as int] as nat)
            + open_count(u, self.side, Dir::Uni, self.next[Dir::Uni as int] as nat)
            + open_count(u, peer_of(self.side), Dir::Bi, self.next_reported_remote[Dir::Bi as int] as nat)
    }

    /// [port, Q2] The send side's invariant (`u`: the send ids `send_streams` covers): every send part is
    /// consistent; one past `Ready` (finished or reset) is counted; the connection has sent within the peer's limit, a
    /// `VarInt` (P4); `buffered_data` covers what the unreset parts buffer; `send_streams` covers the counted parts.
    /// Our opened streams stay within the peer's limit, itself at most 2^60, and the application has accepted only
    /// streams the peer opened.
    pub(super) open spec fn wf_send(&self, u: Set<StreamId>) -> bool {
        &&& forall|id: StreamId| #[trigger] self.send@.contains_key(id) && self.send@[id] is Some
            ==> self.send@[id]->0.wf()
        &&& forall|id: StreamId| #[trigger] self.send@.contains_key(id) && self.send@[id] is Some
            && self.send@[id]->0.state != SendState::Ready ==> self.counted(id)
        &&& self.max_data < varint_bound() && self.data_sent <= self.max_data
        &&& self.buffered_data >= map_sum(self.send@, buffered_fn())
        &&& self.send_streams >= self.send_count(u)
        &&& self.next[Dir::Bi as int] <= self.max[Dir::Bi as int] <= stream_count_bound()
        &&& self.next[Dir::Uni as int] <= self.max[Dir::Uni as int] <= stream_count_bound()
        &&& self.next_reported_remote[Dir::Bi as int] <= self.next_remote[Dir::Bi as int]
        &&& self.next_reported_remote[Dir::Uni as int] <= self.next_remote[Dir::Uni as int]
        // `send_streams` counts what was opened or accepted (bidirectional), less what was freed
        &&& self.send_streams <= self.next[Dir::Bi as int] + self.next[Dir::Uni as int]
            + self.next_reported_remote[Dir::Bi as int]
        &&& self.connection_blocked@.no_duplicates()
        &&& forall|j: int| 0 <= j < self.connection_blocked@.len() ==> self.cb_ok(#[trigger] self.connection_blocked@[j])
    }

    /// [port, Q2] An id in the connection-blocked list: its send part, if held, is marked blocked (`poll`'s
    /// `debug_assert!`), its slot is never `None` (a part created later starts unmarked and must not be listed), and it
    /// lies below its initiator's opened count (no id created later can be listed).
    pub(super) open spec fn cb_ok(&self, id: StreamId) -> bool {
        &&& self.send@.get(id) != Some(None::<Box<Send>>)
        &&& (self.send@.get(id) matches Some(Some(s)) ==> s.connection_blocked)
        &&& self.id_ok(id)
    }

    /// [port, Q2] Host contract for `zero_rtt_rejected` (`Connection`, on the client, when the server rejects 0-RTT
    /// before the handshake completes): every stream we opened is still held, in both parts if bidirectional (nothing
    /// sent in 0-RTT can have been acknowledged, and the server has not seen these streams); the application has
    /// accepted none of the peer's streams; and the peer's send parts buffer nothing.
    pub closed spec fn zero_rtt_ok(&self) -> bool {
        &&& forall|d: Dir, i: u64| (i as nat) < self.next[d as int]
            ==> self.send@.contains_key(#[trigger] StreamId::spec_new(self.side, d, i))
                && (d == Dir::Bi ==> self.recv@.contains_key(StreamId::spec_new(self.side, d, i)))
        &&& self.next_reported_remote[Dir::Bi as int] == 0
        &&& forall|id: StreamId| #[trigger] self.send@.contains_key(id) && id.spec_initiator() != self.side
            ==> buffered_of(self.send@[id]) == 0
    }

    /// [port, Q2] Host contract for `retransmit_all_for_0rtt` (`Connection`, on the client, when 0-RTT data must be
    /// resent in 1-RTT packets): nothing sent on an unreset stream has been acknowledged (0-RTT data is acknowledged
    /// only after the handshake).
    pub closed spec fn zero_rtt_unacked(&self) -> bool {
        forall|id: StreamId| #[trigger] self.send@.contains_key(id) && self.send@[id] is Some
            && self.send@[id]->0.state != SendState::ResetSent ==> {
            let s = self.send@[id]->0;
            &&& s.pending.spec_offset() == s.pending.spec_unacked()
            &&& forall|y: u64| !#[trigger] s.pending.spec_acked(y)
        }
    }

    /// [port, Q2] A stream the state holds has a `VarInt`-sized id (every held index is below 2^60).
    pub(super) proof fn lemma_held_id_value(s: StreamsState, id: StreamId)
        requires s.wf(), s.recv@.contains_key(id) || s.send@.contains_key(id),
        ensures id.spec_value() < varint_bound(),
    {
        assert(s.id_ok(id));
        lemma_stream_id_of_fields(id);
        lemma_spec_new_fields(id.spec_initiator(), id.spec_dir(), id.spec_index());
    }

    pub closed spec fn holds_send(&self, id: StreamId) -> bool {
        self.send@.contains_key(id)
    }

    /// [port, Q2] 1a: every stream queued for MAX_STREAM_DATA (and still able to send one) has read fewer than
    /// `2^62 - stream_receive_window` bytes. The value it announces, bytes read plus the window, is not clamped to a
    /// `VarInt` (MAX_DATA's is); reaching the bound takes more than 2^62/9 bytes on one stream.
    pub closed spec fn msd_fits(&self, ids: Set<StreamId>) -> bool {
        forall|id: StreamId| #[trigger] ids.contains(id) ==> match self.recv@.get(id) {
            Some(Some(StreamRecv::Open(r))) => r.can_send_flow_control_spec()
                ==> asm_read(&r.assembler) + self.stream_receive_window < varint_bound(),
            _ => true,
        }
    }

    /// [port, Q2] `write_control_frames`'s precondition and loop invariant: the state's invariant; the STOP_SENDING ids
    /// are `VarInt`s (host contract: they come from the application's handles and from lost packets); the frame
    /// counters do not overflow (1a); MAX_STREAM_DATA fits (1a, `msd_fits`).
    pub closed spec fn writing_ok(&self, pending: &Retransmits, stats: &FrameStats) -> bool {
        &&& self.wf()
        &&& self.rest_ok(pending, stats, 0)
    }

    /// What the sections of `write_control_frames` from `phase` on need (0 RESET_STREAM, 1 STOP_SENDING, 2 MAX_DATA,
    /// 3 MAX_STREAM_DATA, 4 MAX_STREAMS, 5 STREAMS_BLOCKED, 6 DATA_BLOCKED, 7 STREAM_DATA_BLOCKED). A loop's counter
    /// has room for every item queued; a per-direction section's two counters have room for one frame each.
    pub closed spec fn rest_ok(&self, pending: &Retransmits, stats: &FrameStats, phase: int) -> bool {
        &&& (phase <= 0 ==> stats.reset_stream + pending.reset_stream@.len() <= u64::MAX)
        &&& (phase <= 1 ==> stats.stop_sending + pending.stop_sending@.len() <= u64::MAX
            && forall|j: int| 0 <= j < pending.stop_sending@.len()
                ==> (#[trigger] pending.stop_sending@[j]).id.spec_value() < varint_bound())
        &&& (phase <= 2 ==> stats.max_data < u64::MAX)
        &&& (phase <= 3 ==> stats.max_stream_data + pending.max_stream_data@.len() <= u64::MAX
            && self.msd_fits(pending.max_stream_data@))
        &&& (phase <= 4 ==> stats.max_streams_uni <= u64::MAX - 2 && stats.max_streams_bidi <= u64::MAX - 2)
        &&& (phase <= 5 ==> stats.streams_blocked_uni <= u64::MAX - 2 && stats.streams_blocked_bidi <= u64::MAX - 2)
        &&& (phase <= 6 ==> stats.data_blocked < u64::MAX)
        &&& (phase <= 7 ==> stats.stream_data_blocked + pending.stream_data_blocked@.len() <= u64::MAX)
    }

    /// [port, Q3] `self` is `o` but for the peer's connection-level limit and the coupling's log.
    pub closed spec fn same_but_max_data_log(&self, o: &Self) -> bool {
        *self == (StreamsState { max_data: self.max_data, glog: self.glog, gsent: self.gsent, grecvd: self.grecvd, ..*o })
    }

    /// [port, Q2] `self` is `o` but for the peer's connection-level limit.
    pub closed spec fn same_but_max_data(&self, o: &Self) -> bool {
        *self == (StreamsState { max_data: self.max_data, ..*o })
    }

    /// [port, Q2] What was written on each of the peer's bidirectional streams is at most `limit` (`set_params`).
    pub closed spec fn peer_written_le(&self, limit: u64) -> bool {
        forall|id: StreamId| #[trigger] self.send@.contains_key(id) && self.send@[id] is Some
            && id.spec_initiator() != self.side && id.spec_dir() == Dir::Bi
            ==> self.send@[id]->0.pending.spec_offset() <= limit
    }

    /// [port, Q2] Host contracts on a STREAM frame acknowledged or declared lost (`Connection`'s packet tracking: a
    /// stream byte is in at most one packet in flight), on a held, unreset send part.
    pub closed spec fn ack_ok(&self, frame: frame::StreamMeta) -> bool {
        match self.send@.get(frame.id) {
            Some(Some(s)) => s.state != SendState::ResetSent ==> {
                &&& frame.offsets.end <= s.pending.spec_unsent()
                &&& forall|y: u64| frame.offsets.start <= y && y < frame.offsets.end
                    ==> !#[trigger] s.pending.spec_lost(y)
            },
            _ => true,
        }
    }

    pub closed spec fn lost_ok(&self, frame: frame::StreamMeta) -> bool {
        match self.send@.get(frame.id) {
            Some(Some(s)) => s.state != SendState::ResetSent ==> {
                &&& frame.offsets.end <= s.pending.spec_unsent()
                &&& (frame.offsets.start < frame.offsets.end ==> s.pending.spec_base() <= frame.offsets.start)
                &&& forall|y: u64| frame.offsets.start <= y && y < frame.offsets.end
                    ==> !#[trigger] s.pending.spec_acked(y)
            },
            _ => true,
        }
    }

    pub closed spec fn spec_max_data(&self) -> u64 { self.max_data }

    /// [port, Q2] What `queue_max_stream_id` needs: the limits announced are at most the limits (it holds both with
    /// every part held and while `Chunks` holds one).
    pub closed spec fn queue_ok(&self) -> bool {
        self.sent_max_remote[0] <= self.max_remote[0] && self.sent_max_remote[1] <= self.max_remote[1]
    }

    /// [port, Q2] `Streams::open`, after `next[d] += 1`: still the invariant, the new id is neither held nor listed,
    /// and `send_streams` has room for it.
    pub(super) proof fn lemma_opening(s0: StreamsState, s1: StreamsState, id: StreamId)
        requires
            s0.wf(), id.spec_initiator() == s0.side, id.spec_index() == s0.next[id.spec_dir() as int],
            s0.next[id.spec_dir() as int] < s0.max[id.spec_dir() as int],
            s1 == (StreamsState { next: s1.next, ..s0 }),
            s1.next[id.spec_dir() as int] == s0.next[id.spec_dir() as int] + 1,
            s1.next[1 - id.spec_dir() as int] == s0.next[1 - id.spec_dir() as int],
        ensures
            s1.wf(), !s1.send@.contains_key(id), !s1.recv@.contains_key(id), !s1.connection_blocked@.contains(id),
            s1.send_streams < s1.next[Dir::Bi as int] + s1.next[Dir::Uni as int] + s1.next_reported_remote[Dir::Bi as int],
    {
        lemma_stream_id_of_fields(id);
        if s0.send@.contains_key(id) { assert(s0.id_ok(id)); }
        if s0.recv@.contains_key(id) { assert(s0.id_ok(id)); }
        if s0.connection_blocked@.contains(id) {
            let j = choose|j: int| 0 <= j < s0.connection_blocked@.len() && s0.connection_blocked@[j] == id;
            assert(s0.cb_ok(s0.connection_blocked@[j]));
        }
        assert forall|j: int| 0 <= j < s1.connection_blocked@.len() implies s1.cb_ok(#[trigger] s1.connection_blocked@[j]) by {
            assert(s0.cb_ok(s0.connection_blocked@[j]));
        }
        assert forall|x: StreamId| #[trigger] s1.recv@.contains_key(x) implies s1.id_ok(x)
            && !(x.spec_initiator() == s1.side && x.spec_dir() == Dir::Uni) by { assert(s0.id_ok(x)); }
        assert forall|x: StreamId| #[trigger] s1.send@.contains_key(x) implies s1.id_ok(x)
            && !(x.spec_initiator() != s1.side && x.spec_dir() == Dir::Uni) by { assert(s0.id_ok(x)); }
    }

    /// [port, Q2] `Streams::open`, after `insert_local` and `send_streams += 1`: the invariant again.
    pub(super) proof fn lemma_opened(s1: StreamsState, s2: StreamsState, id: StreamId)
        requires
            s1.wf(), id.spec_initiator() == s1.side, id.spec_index() < s1.next[id.spec_dir() as int],
            !s1.send@.contains_key(id), !s1.recv@.contains_key(id), !s1.connection_blocked@.contains(id),
            s1.send_streams < s1.next[Dir::Bi as int] + s1.next[Dir::Uni as int] + s1.next_reported_remote[Dir::Bi as int],
            s2 == (StreamsState {
                send: s2.send, recv: s2.recv, free_recv: s2.free_recv, send_streams: s2.send_streams, ..s1
            }),
            s2.send_streams == s1.send_streams + 1,
            s2.send@ == s1.send@.insert(id, None),
            s2.free_recv@.len() <= s1.free_recv@.len(),
            forall|i: int| 0 <= i < s2.free_recv@.len() ==> #[trigger] s2.free_recv@[i] == s1.free_recv@[i],
            id.spec_dir() == Dir::Bi ==> s2.recv@ == s1.recv@.insert(id, s2.recv@[id])
                && (s2.recv@[id] matches Some(sr) ==> sr is Free && slot_ok(sr, s1.stream_receive_window)),
            id.spec_dir() == Dir::Uni ==> s2.recv@ == s1.recv@,
        ensures s2.wf(),
    {
        let peer = peer_of(s1.side);
        let d = id.spec_dir();
        lemma_map_sum_insert(s1.send@, buffered_fn(), id, None);
        assert(s2.ids() =~= s1.ids().insert(id));
        assert(s2.send@.dom() =~= s1.send@.dom().insert(id));
        lemma_count_insert(s1.ids(), id, peer, Dir::Bi, s1.next_remote[Dir::Bi as int] as nat);
        lemma_count_insert(s1.ids(), id, peer, Dir::Uni, s1.next_remote[Dir::Uni as int] as nat);
        let v = s1.send@.dom();
        lemma_count_insert(v, id, s1.side, Dir::Bi, s1.next[Dir::Bi as int] as nat);
        lemma_count_insert(v, id, s1.side, Dir::Uni, s1.next[Dir::Uni as int] as nat);
        lemma_count_insert(v, id, peer, Dir::Bi, s1.next_reported_remote[Dir::Bi as int] as nat);
        assert forall|j: int| 0 <= j < s2.connection_blocked@.len() implies s2.cb_ok(#[trigger] s2.connection_blocked@[j]) by {
            assert(s1.cb_ok(s1.connection_blocked@[j]));
        }
        assert forall|x: StreamId| #[trigger] s2.recv@.contains_key(x) implies s2.id_ok(x)
            && !(x.spec_initiator() == s2.side && x.spec_dir() == Dir::Uni) by {
            if x != id { assert(s1.recv@.contains_key(x)); assert(s1.id_ok(x)); }
        }
        assert forall|x: StreamId| #[trigger] s2.send@.contains_key(x) implies s2.id_ok(x)
            && !(x.spec_initiator() != s2.side && x.spec_dir() == Dir::Uni) by {
            if x != id { assert(s1.send@.contains_key(x)); assert(s1.id_ok(x)); }
        }
        assert forall|i: int| 0 <= i < s2.free_recv@.len() implies (#[trigger] s2.free_recv@[i]) is Free
            && slot_ok(s2.free_recv@[i], s2.stream_receive_window) by {
            assert(s2.free_recv@[i] == s1.free_recv@[i]);
        }
    }

    /// [port, Q2] `Streams::accept`: the peer's next stream is reported; a bidirectional one now counts for
    /// `send_streams`.
    pub(super) proof fn lemma_accepted(s0: StreamsState, s1: StreamsState, d: Dir)
        requires
            s0.wf(), s0.next_reported_remote[d as int] < s0.next_remote[d as int],
            s1 == (StreamsState { next_reported_remote: s1.next_reported_remote, send_streams: s1.send_streams, ..s0 }),
            s1.next_reported_remote[d as int] == s0.next_reported_remote[d as int] + 1,
            s1.next_reported_remote[1 - d as int] == s0.next_reported_remote[1 - d as int],
            s1.send_streams == s0.send_streams + if d == Dir::Bi { 1usize } else { 0usize },
        ensures s1.wf(),
    {
        let peer = peer_of(s0.side);
        let v = s0.send@.dom();
        if d == Dir::Bi {
            lemma_count_insert(Set::empty(), StreamId::spec_new(peer, Dir::Bi, s0.next_reported_remote[0]), peer,
                Dir::Bi, 0);
        }
        assert forall|x: StreamId| #[trigger] s1.send@.contains_key(x) && s1.send@[x] is Some
            && s1.send@[x]->0.state != SendState::Ready implies s1.counted(x) by {
            assert(s0.counted(x));
        }
    }

    /// [port, Q2] `Streams::remote_open_streams`'s arithmetic.
    pub(super) proof fn lemma_remote_open(s: StreamsState, d: Dir)
        requires s.wf(),
        ensures
            s.allocated_remote_count[d as int] <= s.max_remote[d as int],
            s.max_remote[d as int] - s.allocated_remote_count[d as int] <= s.next_remote[d as int],
    {
        lemma_count_le(s.ids(), peer_of(s.side), d, s.next_remote[d as int] as nat);
    }

    /// [port, Q2] Putting a receive part back (`Chunks::finalize`): from `stream_freed`'s precondition for it back to
    /// the invariant.
    pub(super) proof fn lemma_recv_reinserted(s0: StreamsState, s1: StreamsState, id: StreamId, sr: StreamRecv)
        requires
            s0.wf_freeing(id, StreamHalf::Recv), sr is Open, slot_ok(sr, s0.stream_receive_window),
            s1.recv@ == s0.recv@.insert(id, Some(sr)),
            s1 == (StreamsState { recv: s1.recv, ..s0 }),
        ensures s1.wf(),
    {
        assert(s1.ids() =~= s0.ids().insert(id));
        assert forall|x: StreamId| #[trigger] s1.recv@.contains_key(x) implies s1.id_ok(x)
            && !(x.spec_initiator() == s1.side && x.spec_dir() == Dir::Uni) by {
            if x != id { assert(s0.recv@.contains_key(x)); }
        }
    }
    pub closed spec fn spec_data_sent(&self) -> u64 { self.data_sent }
    pub closed spec fn spec_send_window(&self) -> u64 { self.send_window }
    pub closed spec fn spec_buffered_data(&self) -> u64 { self.buffered_data }

    /// [port, Q2] Removing a send part past `Ready` leaves the state in `stream_freed`'s precondition for it, with
    /// `buffered_data` still covering the rest.
    pub(super) proof fn lemma_send_removed(s0: StreamsState, s1: StreamsState, id: StreamId)
        requires
            s0.wf(), s0.send@.contains_key(id),
            s0.send@[id] matches Some(s) && s.state != SendState::Ready,
            s1.send@ == s0.send@.remove(id),
            s1.buffered_data >= map_sum(s1.send@, buffered_fn()),
            s1 == (StreamsState { send: s1.send, buffered_data: s1.buffered_data, ..s0 }),
        ensures s1.wf_freeing(id, StreamHalf::Send),
    {
        assert(s1.ids().insert(id) =~= s0.ids());
        assert(s1.send@.dom().insert(id) =~= s0.send@.dom());
        assert forall|x: StreamId| #[trigger] s1.send@.contains_key(x) implies s1.id_ok(x)
            && !(x.spec_initiator() != s1.side && x.spec_dir() == Dir::Uni) by {
            assert(s0.send@.contains_key(x));
        }
        assert(s0.id_ok(id));
        assert(s0.counted(id));
    }

    pub(super) open spec fn wf_recv(&self) -> bool {
        &&& self.stream_receive_window < varint_bound()
        &&& forall|id: StreamId| #[trigger] self.recv@.contains_key(id) && self.recv@[id] is Some
            ==> slot_ok(self.recv@[id]->0, self.stream_receive_window)
        &&& forall|i: int| 0 <= i < self.free_recv@.len()
            ==> (#[trigger] self.free_recv@[i]) is Free && slot_ok(self.free_recv@[i], self.stream_receive_window)
        &&& self.data_recvd <= self.local_max_data
        &&& vi(self.sent_max_data) <= self.local_max_data
    }

    /// [port, Q2] The stream ids the state holds, in either part.
    pub(super) open spec fn ids(&self) -> Set<StreamId> {
        self.recv@.dom().union(self.send@.dom())
    }

    /// [port, Q2] Stream counts in direction `d`, `u` being the ids counted as open (P1): the peer has opened fewer
    /// streams than its limit allows and at most 2^60 (ids are `VarInt`s); what is allocated is the limit's unused
    /// part plus the open streams; the limit last announced is at most the limit.
    pub(super) open spec fn counts_dir(&self, d: Dir, u: Set<StreamId>) -> bool {
        let i = d as int;
        &&& self.next_remote[i] <= self.max_remote[i]
        &&& self.next_remote[i] <= stream_count_bound()
        &&& self.allocated_remote_count[i] <= stream_count_bound()
        &&& self.max_concurrent_remote_count[i] <= stream_count_bound()
        &&& self.sent_max_remote[i] <= self.max_remote[i]
        &&& self.allocated_remote_count[i] + self.next_remote[i]
            == self.max_remote[i] + open_count(u, peer_of(self.side), d, self.next_remote[i] as nat)
    }

    /// [port, Q2] Every id held lies below its initiator's opened count, and a peer's unidirectional stream has no
    /// send part.
    pub(super) open spec fn id_ok(&self, id: StreamId) -> bool {
        &&& (id.spec_initiator() != self.side ==> id.spec_index() < self.next_remote[id.spec_dir() as int])
        &&& (id.spec_initiator() == self.side ==> id.spec_index() < self.next[id.spec_dir() as int])
    }

    pub(super) open spec fn ids_ok(&self) -> bool {
        &&& forall|id: StreamId| #[trigger] self.recv@.contains_key(id) ==> self.id_ok(id)
            && !(id.spec_initiator() == self.side && id.spec_dir() == Dir::Uni)
        &&& forall|id: StreamId| #[trigger] self.send@.contains_key(id) ==> self.id_ok(id)
            && !(id.spec_initiator() != self.side && id.spec_dir() == Dir::Uni)
    }

    /// [port, Q2] `stream_freed`'s precondition: the state's invariant, except that `id`'s `half` has just been
    /// removed, so the counts still include `id`.
    pub(super) open spec fn wf_freeing(&self, id: StreamId, half: StreamHalf) -> bool {
        &&& self.wf_send(if half == StreamHalf::Send { self.send@.dom().insert(id) } else { self.send@.dom() })
        &&& (half == StreamHalf::Send ==> self.counted(id))
        &&& self.wf_recv()
        &&& self.counts_dir(Dir::Bi, self.ids().insert(id)) && self.counts_dir(Dir::Uni, self.ids().insert(id))
        &&& self.ids_ok()
        &&& self.id_ok(id)
        &&& (id.spec_initiator() != self.side && id.spec_dir() == Dir::Uni ==> half == StreamHalf::Recv
            && !self.send@.contains_key(id))
        &&& (half == StreamHalf::Recv ==> !self.recv@.contains_key(id)
            && !(id.spec_initiator() == self.side && id.spec_dir() == Dir::Uni))
        &&& (half == StreamHalf::Send ==> !self.send@.contains_key(id))
    }

    /// [port, Q2] Removing a held receive part leaves the state in `stream_freed`'s precondition for it.
    pub(super) proof fn lemma_recv_removed(s0: StreamsState, s1: StreamsState, id: StreamId)
        requires
            s0.wf(), s0.recv@.contains_key(id),
            s1.recv@ == s0.recv@.remove(id),
            s1 == (StreamsState { recv: s1.recv, ..s0 }),
        ensures s1.wf_freeing(id, StreamHalf::Recv),
    {
        assert(s1.ids().insert(id) =~= s0.ids());
        assert forall|x: StreamId| #[trigger] s1.recv@.contains_key(x) && s1.recv@[x] is Some
            implies slot_ok(s1.recv@[x]->0, s1.stream_receive_window) by {
            assert(s0.recv@.contains_key(x));
        }
        assert forall|x: StreamId| #[trigger] s1.recv@.contains_key(x) implies s1.id_ok(x) by {
            assert(s0.recv@.contains_key(x));
        }
        assert(s0.id_ok(id));
    }

    /// [port, Q2] Accessors for contracts outside this module (some fields are private to it).
    pub closed spec fn spec_window(&self) -> u64 { self.stream_receive_window }
    pub closed spec fn spec_data_recvd(&self) -> u64 { self.data_recvd }
    pub closed spec fn spec_local_max_data(&self) -> u64 { self.local_max_data }
    pub(super) closed spec fn spec_recv(&self) -> Map<StreamId, Option<StreamRecv>> { self.recv@ }
    pub(super) closed spec fn spec_free_recv(&self) -> Seq<StreamRecv> { self.free_recv@ }
    pub closed spec fn spec_next(&self, d: Dir) -> u64 { self.next[d as int] }

    #[allow(unreachable_pub)] // fuzzing only
    pub fn new(
        side: Side,
        max_remote_uni: VarInt,
        max_remote_bi: VarInt,
        send_window: u64,
        receive_window: VarInt,
        stream_receive_window: VarInt,
    ) -> (r: Self)
        requires
            // configuration contract (RFC 9000 §4.6: a stream limit above 2^60 cannot be announced)
            vi(max_remote_uni) <= stream_count_bound(), vi(max_remote_bi) <= stream_count_bound(),
        ensures r.wf(), r.pristine_off(),
    {
        Self {
            side,
            send: FxHashMap::default(),
            recv: FxHashMap::default(),
            free_recv: Vec::new(),
            next: [0, 0],
            max: [0, 0],
            max_remote: [max_remote_bi.into(), max_remote_uni.into()],
            sent_max_remote: [max_remote_bi.into(), max_remote_uni.into()],
            allocated_remote_count: [max_remote_bi.into(), max_remote_uni.into()],
            max_concurrent_remote_count: [max_remote_bi.into(), max_remote_uni.into()],
            flow_control_adjusted: false,
            next_remote: [0, 0],
            opened: [false, false],
            next_reported_remote: [0, 0],
            send_streams: 0,
            pending: PendingStreamsQueue::new(),
            events: VecDeque::new(),
            connection_blocked: Vec::new(),
            max_data: 0,
            receive_window: receive_window.into(),
            local_max_data: receive_window.into(),
            sent_max_data: receive_window,
            data_sent: 0,
            data_recvd: 0,
            buffered_data: 0,
            send_window,
            stream_receive_window: stream_receive_window.into(),
            initial_max_stream_data_uni: 0u32.into(),
            initial_max_stream_data_bidi_local: 0u32.into(),
            initial_max_stream_data_bidi_remote: 0u32.into(),
            receive_window_shrink_debt: 0,
            streams_blocked: [false, false],
            data_blocked_limit: None,
            // [port, Q3, ghost] the coupling starts at `set_params`
            glog: Tracked(crate::protocol::ghost_log_handle::GLog::new_from(vstd::pervasive::arbitrary(), vstd::pervasive::arbitrary())), // [Q8-1] replaced at `set_params`
            gon: Ghost(false),
            gsent: Tracked(crate::protocol::ghost_log_io::IoRec::new()),
            grecvd: Tracked(crate::protocol::ghost_log_io::IoRec::new()),
        }
    }

    pub(crate) fn set_params(&mut self, params: &TransportParameters)
        requires
            old(self).wf(),
            // host contracts (quinn's `TransportParameters::read` and `validate_resumption_from`): the stream limits are
            // at most 2^60 and not below the streams already opened (0-RTT); the limit for the peer's bidirectional
            // streams is not below what was written on them
            vi(params.initial_max_streams_bidi) <= stream_count_bound(),
            vi(params.initial_max_streams_uni) <= stream_count_bound(),
            old(self).spec_next(Dir::Bi) <= vi(params.initial_max_streams_bidi),
            old(self).spec_next(Dir::Uni) <= vi(params.initial_max_streams_uni),
            old(self).peer_written_le(vi(params.initial_max_stream_data_bidi_local)),
        ensures
            self.wf(),
            // [Q3] from the state `new` left (no 0-RTT), the coupling starts with an empty log
            old(self).pristine_off() ==> self.coupled() && self.spec_glog().len() == 0,
            // [A24] and the I/O records with it: empty (nothing has crossed since the coupling began)
            crate::protocol::ghost_log_io::sent_same(Seq::<qt::Frame>::empty(), self.sent_rec()), crate::protocol::ghost_log_io::recvd_same(Seq::<qt::Frame>::empty(), self.recvd_rec()),
    {
        broadcast use couple::lemma_rel_format; // [StateMatch] `coupled` in the format <==> `rel`
        let ghost start = old(self).pristine_off();
        self.initial_max_stream_data_uni = params.initial_max_stream_data_uni;
        self.initial_max_stream_data_bidi_local = params.initial_max_stream_data_bidi_local;
        self.initial_max_stream_data_bidi_remote = params.initial_max_stream_data_bidi_remote;
        self.max[Dir::Bi as usize] = params.initial_max_streams_bidi.into();
        self.max[Dir::Uni as usize] = params.initial_max_streams_uni.into();
        self.received_max_data(params.initial_max_data);
        // [port, T3] `for (&id, slot) in self.send.iter_mut()` as a key-snapshot loop with `get_mut` (mutable iteration
        // has no vstd model), as in raft-rs
        let ids = crate::ports::quinn::shims::stream_keys_of(&self.send);
        let ghost s1 = *self;
        let ghost lim = vi(params.initial_max_stream_data_bidi_local);
        for k in 0..ids.len()
            invariant
                self.wf(), lim == vi(params.initial_max_stream_data_bidi_local), lim < varint_bound(),
                self.peer_written_le(lim),
                ids@.to_set() == self.send@.dom(),
                *self == (StreamsState { send: self.send, ..s1 }),
        {
            let id = ids[k];
            proof { assert(ids@.contains(id)); assert(ids@.to_set().contains(id)); }
            let ghost s2 = *self;
            let slot = self.send.get_mut(&id).unwrap();
            // [port, T3, let chain] `if c && let p = e { .. }` -> `if c { if let p = e { .. } }` (no else)
            if id.initiator() != self.side && id.dir() == Dir::Bi {
                if let Some(s) = slot.as_mut() {
                    s.max_data = params.initial_max_stream_data_bidi_local.into();
                }
            }
            proof {
                lemma_map_sum_insert(s2.send@, buffered_fn(), id, self.send@[id]);
                assert(self.send@.dom() =~= s2.send@.dom());
            }
        }
        // [port, Q3, ghost] start the coupling: the endpoint `init_endpoint` gives for both sides' parameters, an
        // empty log, and the spec constants the configuration fixes (coupling.md §4, §5)
        let ghost g0 = qe::init_endpoint(couple::side_v(self.side),
            qt::DirPair { bi: self.max[0] as nat, uni: self.max[1] as nat },
            qt::DirPair { bi: self.sent_max_remote[0] as nat, uni: self.sent_max_remote[1] as nat },
            self.receive_window as nat, self.max_data as nat);
        let ghost c = qe::Config {
            rx_init_local_bi: self.stream_receive_window as nat,
            rx_init_remote_bi: self.stream_receive_window as nat,
            rx_init_remote_uni: self.stream_receive_window as nat,
            tx_init_local_bi: vi(self.initial_max_stream_data_bidi_remote) as nat,
            tx_init_local_uni: vi(self.initial_max_stream_data_uni) as nat,
            tx_init_remote_bi: vi(self.initial_max_stream_data_bidi_local) as nat,
        };
        self.glog = Tracked(crate::protocol::ghost_log_handle::GLog::new_from(g0, c)); // [port, Q3, ghost] [Q8-1] the log's handle: it starts from `g0`, bound to `c`
        self.gon = Ghost(start); // [port, Q3, ghost]
        self.gsent = Tracked(crate::protocol::ghost_log_io::IoRec::new()); // [Q8-2] the records start with the coupling
        self.grecvd = Tracked(crate::protocol::ghost_log_io::IoRec::new());
        proof { assert(crate::protocol::ghost_log_exec::picks(Seq::<ql::Entry>::empty(), couple::sent_of()) =~= Seq::<qt::Frame>::empty()); assert(crate::protocol::ghost_log_exec::picks(Seq::<ql::Entry>::empty(), couple::recv_of()) =~= Seq::<qt::Frame>::empty()); }
        proof {
            reveal(couple::coupled_ghost);
            reveal(couple::rel_v);
            ql::lemma_empty_log(c, g0);
            assert(ql::fresh_endpoint(g0));
            if start {
                assert forall|id: StreamId| !#[trigger] self.send@.contains_key(id) && !self.recv@.contains_key(id) by {
                    assert(ids@.to_set().contains(id) == self.send@.dom().contains(id));
                }
                assert(qe::recv_total(g0) == 0);
                assert(qe::consumed_total(g0) == 0);
                assert(couple::out_total(g0) == 0);
                assert(couple::rel(*self, g0, c));
            }
        }
    }

    /// Ensure we have space for at least a full flow control window of remotely-initiated streams
    /// to be open, and notify the peer if the window has moved
    fn ensure_remote_streams(&mut self, dir: Dir)
        requires
            old(self).allocated_remote_count[dir as int] <= stream_count_bound(),
            old(self).max_concurrent_remote_count[dir as int] <= stream_count_bound(),
            old(self).max_remote[dir as int] <= old(self).allocated_remote_count[dir as int] + stream_count_bound(),
        ensures
            ({
                let i = dir as int;
                let a = old(self).allocated_remote_count[i];
                let c = old(self).max_concurrent_remote_count[i];
                let n = if c > a { (c - a) as u64 } else { 0u64 };
                &&& self.allocated_remote_count[i] == a + n
                &&& self.max_remote[i] == old(self).max_remote[i] + n
                &&& self.allocated_remote_count[1 - i] == old(self).allocated_remote_count[1 - i]
                &&& self.max_remote[1 - i] == old(self).max_remote[1 - i]
                &&& *self == (StreamsState {
                    allocated_remote_count: self.allocated_remote_count,
                    max_remote: self.max_remote,
                    ..*old(self)
                })
            }),
    {
        let new_count = self.max_concurrent_remote_count[dir as usize]
            .saturating_sub(self.allocated_remote_count[dir as usize]);
        self.allocated_remote_count[dir as usize] += new_count;
        self.max_remote[dir as usize] += new_count;
    }

    pub(crate) fn zero_rtt_rejected(&mut self)
        requires old(self).wf(), old(self).zero_rtt_ok(),
        ensures self.wf(),
            crate::protocol::ghost_log_io::sent_same(old(self).sent_rec(), self.sent_rec()), crate::protocol::ghost_log_io::recvd_same(old(self).recvd_rec(), self.recvd_rec()), // [A24] no I/O
    {
        let ghost s0 = *self;
        let ghost me = self.side;
        // Revert to initial state for outgoing streams
        for dir in it: Dir::iter()
            invariant
                s0.wf(), s0.zero_rtt_ok(), me == s0.side, 0 <= it.index() <= 2,
                *self == (StreamsState {
                    recv: self.recv, send: self.send, next: self.next, sent_max_remote: self.sent_max_remote, ..s0
                }),
                forall|x: StreamId| x.spec_initiator() != me ==> (#[trigger] self.send@.contains_key(x)
                    == s0.send@.contains_key(x)),
                forall|x: StreamId| x.spec_initiator() != me ==> (#[trigger] self.recv@.contains_key(x)
                    == s0.recv@.contains_key(x)),
                forall|x: StreamId| x.spec_initiator() == me ==> (#[trigger] self.send@.contains_key(x)
                    == (s0.send@.contains_key(x) && !processed(x.spec_dir(), it.index()))),
                forall|x: StreamId| x.spec_initiator() == me ==> (#[trigger] self.recv@.contains_key(x)
                    == (s0.recv@.contains_key(x) && !processed(x.spec_dir(), it.index()))),
                forall|x: StreamId| #[trigger] self.send@.contains_key(x) ==> self.send@[x] == s0.send@[x],
                forall|x: StreamId| #[trigger] self.recv@.contains_key(x) ==> self.recv@[x] == s0.recv@[x],
                self.next[Dir::Bi as int] == if processed(Dir::Bi, it.index()) { 0 } else { s0.next[Dir::Bi as int] },
                self.next[Dir::Uni as int] == if processed(Dir::Uni, it.index()) { 0 } else { s0.next[Dir::Uni as int] },
                self.sent_max_remote[Dir::Bi as int] <= s0.sent_max_remote[Dir::Bi as int],
                self.sent_max_remote[Dir::Uni as int] <= s0.sent_max_remote[Dir::Uni as int],
        {
            for i in 0..self.next[dir as usize]
                invariant
                    s0.wf(), s0.zero_rtt_ok(), me == s0.side, 0 <= it.index() < 2, dir == dir_at(it.index()),
                    !processed(dir, it.index()), processed(dir, it.index() + 1),
                    self.next[dir as int] == s0.next[dir as int],
                    *self == (StreamsState {
                        recv: self.recv, send: self.send, next: self.next, sent_max_remote: self.sent_max_remote, ..s0
                    }),
                    forall|x: StreamId| x.spec_initiator() != me ==> (#[trigger] self.send@.contains_key(x)
                        == s0.send@.contains_key(x)),
                    forall|x: StreamId| x.spec_initiator() != me ==> (#[trigger] self.recv@.contains_key(x)
                        == s0.recv@.contains_key(x)),
                    forall|x: StreamId| x.spec_initiator() == me && x.spec_dir() != dir ==> (
                        #[trigger] self.send@.contains_key(x) == (s0.send@.contains_key(x)
                            && !processed(x.spec_dir(), it.index()))),
                    forall|x: StreamId| x.spec_initiator() == me && x.spec_dir() != dir ==> (
                        #[trigger] self.recv@.contains_key(x) == (s0.recv@.contains_key(x)
                            && !processed(x.spec_dir(), it.index()))),
                    forall|x: StreamId| x.spec_initiator() == me && x.spec_dir() == dir ==> (
                        #[trigger] self.send@.contains_key(x) == (s0.send@.contains_key(x) && x.spec_index() >= i)),
                    forall|x: StreamId| x.spec_initiator() == me && x.spec_dir() == dir ==> (
                        #[trigger] self.recv@.contains_key(x) == (s0.recv@.contains_key(x) && x.spec_index() >= i)),
                    forall|x: StreamId| #[trigger] self.send@.contains_key(x) ==> self.send@[x] == s0.send@[x],
                    forall|x: StreamId| #[trigger] self.recv@.contains_key(x) ==> self.recv@[x] == s0.recv@[x],
                    self.next[Dir::Bi as int] == if processed(Dir::Bi, it.index()) { 0 } else { s0.next[Dir::Bi as int] },
                    self.next[Dir::Uni as int] == if processed(Dir::Uni, it.index()) { 0 } else { s0.next[Dir::Uni as int] },
                    self.sent_max_remote[Dir::Bi as int] <= s0.sent_max_remote[Dir::Bi as int],
                    self.sent_max_remote[Dir::Uni as int] <= s0.sent_max_remote[Dir::Uni as int],
            {
                // We don't bother calling `stream_freed` here because we explicitly reset affected
                // counters below.
                let id = StreamId::new(self.side, dir, i);
                proof {
                    assert(s0.send@.contains_key(StreamId::spec_new(me, dir, i)));
                    lemma_spec_new_fields(me, dir, i);
                    assert forall|x: StreamId| x.spec_initiator() == me && x.spec_dir() == dir && x.spec_index() == i
                        implies x == id by { lemma_stream_id_of_fields(x); }
                }
                self.send.remove(&id).unwrap();
                if let Dir::Bi = dir {
                    self.recv.remove(&id).unwrap();
                }
            }
            self.next[dir as usize] = 0;

            // If 0-RTT was rejected, any flow control frames we sent were lost.
            if self.flow_control_adjusted {
                // Conservative approximation of whatever we sent in transport parameters
                self.sent_max_remote[dir as usize] = 0;
            }
        }

        self.pending.clear();
        self.send_streams = 0;
        self.data_sent = 0;
        self.buffered_data = 0;
        self.connection_blocked.clear();
        self.data_blocked_limit = None;
        proof {
            // every stream of ours was below its direction's opened count, so all of them are gone
            assert forall|x: StreamId| #[trigger] self.send@.contains_key(x) implies x.spec_initiator() != me by {
                if x.spec_initiator() == me { assert(s0.send@.contains_key(x)); assert(s0.id_ok(x)); }
            }
            assert forall|x: StreamId| #[trigger] self.recv@.contains_key(x) implies x.spec_initiator() != me by {
                if x.spec_initiator() == me { assert(s0.recv@.contains_key(x)); assert(s0.id_ok(x)); }
            }
            assert forall|x: StreamId| #[trigger] self.send@.contains_key(x) implies buffered_of(self.send@[x]) == 0 by {
                assert(s0.send@.contains_key(x));
            }
            lemma_map_sum_zero(self.send@, buffered_fn());
            let peer = peer_of(me);
            assert forall|e: Dir, j: u64| (j as nat) < s0.next_remote[e as int]
                implies (s0.ids().contains(#[trigger] StreamId::spec_new(peer, e, j))
                    == self.ids().contains(StreamId::spec_new(peer, e, j))) by {
                lemma_spec_new_fields(peer, e, j);
            }
            lemma_count_frame(s0.ids(), self.ids(), peer, Dir::Bi, s0.next_remote[Dir::Bi as int] as nat);
            lemma_count_frame(s0.ids(), self.ids(), peer, Dir::Uni, s0.next_remote[Dir::Uni as int] as nat);
        }
    }

    /// Process incoming stream frame
    ///
    /// If successful, returns whether a `MAX_DATA` frame needs to be transmitted
    #[verifier::rlimit(60)] // [port, Q3] the coupling's proof (passes at 30 alone; coupling.md §8.4)
    pub(crate) fn received(
        &mut self,
        frame: frame::Stream,
        payload_len: usize,
    ) -> (r: Result<ShouldTransmit, TransportError>)
        requires
            old(self).wf(),
            // host contract (the frame decoder): ids and offsets are `VarInt`s, a payload fits a datagram
            frame.id.spec_value() < varint_bound(), frame.offset < varint_bound(), frame.data@.len() < varint_bound(),
            frame.data@.len() <= payload_len < max_payload(),
        ensures
            self.wf(),
            // [Q3] one reception step (IOMatch: the frame handed in), then `Free` when the code disposes of a stopped
            // stream at its FIN; the error iff the spec's. Premises (coupling.md §6): D10 and D1 (the peer stays
            // within the MAX_STREAMS and MAX_DATA we advertised), D5 (masked: a frame on a reset stream that the spec
            // rejects), D19 (the frame ends below 2^62). D18 (decision 2026-11-05, a spec widening): when the
            // reassembly limit is hit (INTERNAL_ERROR), the reception stands as logged and the spec's `Close` is
            // enabled, the step the host takes when it closes the connection
            ({
                let x = couple::sid(frame.id);
                let end = frame.offset + frame.data@.len();
                let f = qt::Frame::Stream { id: x, off: frame.offset as nat, data: frame.data@, fin: frame.fin };
                let internal = r matches Err(e) && te_code(e) == 0x1;
                old(self).coupled_live() && old(self).peer_id_ok(frame.id) && old(self).peer_credit_ok(x, end as nat)
                    && !old(self).d5_masked(x, end as nat, frame.fin) && end < varint_bound()
                    && old(self).peer_bytes_ok(frame)
                ==> if internal { self.logged_recv(old(self), f) && self.close_ok() } else {
                    &&& self.coupled() && (self.logged_recv(old(self), f) || self.logged_recv_free(old(self), f, x))
                    &&& (r is Err <==> self.conn_err() is Some)
                    &&& (r matches Err(e) ==> self.conn_err() == Some(couple::err_v(e)))
                }
            }),
            !old(self).coupled_live() ==> self.gsame(old(self)),
    {
        broadcast use couple::lemma_rel_format; // [StateMatch] `coupled` in the format <==> `rel`
        let id = frame.id;
        // [port, Q3, ghost] the step, logged first (coupling.md §4)
        let ghost live = old(self).coupled_live();
        let ghost x = couple::sid(id);
        let ghost off = frame.offset as nat;
        let ghost dat = frame.data@;
        let ghost fin = frame.fin;
        let ghost end = off + dat.len();
        let ghost f = qt::Frame::Stream { id: x, off, data: dat, fin };
        let ghost ok = live && old(self).peer_id_ok(id) && old(self).peer_credit_ok(x, end)
            && !old(self).d5_masked(x, end, fin) && end < varint_bound() && old(self).peer_bytes_ok(frame);
        let ghost g0 = self.g();
        let ghost c = self.glog@.consts();
        let ghost g1 = couple::recv_post(c, g0, f);
        let ghost s_in = *self;
        let ghost gm = qe::open_remote(c, g0, x);
        let ghost r = qe::rx_of(gm, x);
        let ghost r2 = couple::stream_rx(r, off, dat, fin);
        let ghost rf = qe::Rx { freed: true, ..r2 };
        proof {
            if live {
                Self::lemma_log_recv(*self, f);
                couple::lemma_recv_post_stream(*self, g0, c, id, off, dat, fin);
                couple::lemma_rel_counters(*self, g0, c);
                lemma_stream_id_of_fields(id);
                couple::lemma_side_v(self.side, id.spec_initiator());
            }
        }
        proof { if live { reveal(couple::coupled_ghost); couple::glog_rec(self.glog.borrow_mut(), self.grecvd.borrow_mut(), couple::recv_rec(f, g1)); } } // [Q8-1] // [port, Q3, ghost]
        self.validate_receive_id(id).inspect_err(|_| {
            debug!("received illegal STREAM frame");
        })?;

        let ghost s_pre = *self;
        proof { couple::lemma_rel_code(s_in, s_pre, g0, c); }
        self.insert_remote(id);
        let ghost s_a = *self;
        proof {
            if ok {
                couple::lemma_rel_open_remote(s_in, s_pre, s_a, id, g0, c);
                couple::lemma_rel_counters(s_a, gm, c);
                couple::lemma_rel_rx_slot(s_a, gm, c, id);
                if !s_in.recv@.contains_key(id) && s_a.recv@.contains_key(id) && s_a.recv@[id] is Some {
                    // a new slot: a recycled part, fresh
                    let jj = choose|jj: int| 0 <= jj < s_pre.free_recv@.len() && s_pre.free_recv@[jj] == s_a.recv@[id]->0;
                    assert(couple::free_ok(s_in));
                    assert(s_in.free_recv@[jj] == s_pre.free_recv@[jj]);
                }
            }
        }

        // [port, T3] `.map(|opt| get_or_insert_recv(opt, w))` -> the equivalent `match` (Verus does not carry a
        // closure's `&mut` result through `Option::map`)
        let Some(rs) = (match self.recv.get_mut(&id) {
            Some(opt) => Some(get_or_insert_recv(opt, self.stream_receive_window)),
            None => None,
        })
        else {
            trace!("dropping frame for closed stream");
            proof { if ok { couple::lemma_rel_views(s_a, *self, g1, c); } } // [port, Q3]
            return Ok(ShouldTransmit(false));
        };

        if !rs.is_receiving() {
            trace!("dropping frame for finished stream");
            // [port, Q3] a reset stream: the spec's update (largest offset, data) is not read by `rel`
            proof { if ok { couple::lemma_rx_totals(gm, x, r2); couple::lemma_rel_rx_update(s_a, *self, id, gm, c, r2); } }
            return Ok(ShouldTransmit(false));
        }

        // [port, Q3] the part the slot hands out reads as the spec's: a new one is fresh
        proof {
            if ok && s_a.recv@[id] is None {
                couple::lemma_fresh_recv(*rs, self.stream_receive_window);
            }
        }
        let (new_bytes, closed) =
            rs.ingest(frame, payload_len, self.data_recvd, self.local_max_data, Ghost(r.data), Ghost(r.delivered))?;
        self.data_recvd = self.data_recvd.saturating_add(new_bytes);

        if !rs.stopped {
            self.events.push_back(StreamEvent::Readable { id });
            proof { if ok { couple::lemma_rx_totals(gm, x, r2); couple::lemma_rel_rx_update(s_a, *self, id, gm, c, r2); } }
            return Ok(ShouldTransmit(false));
        }

        // Stopped streams become closed instantly on FIN, so check whether we need to clean up
        if closed {
            let ghost s0 = *self;
            let rs = self.recv.remove(&id).flatten().unwrap();
            proof { Self::lemma_recv_removed(s0, *self, id); }
            self.stream_recv_freed(id, rs);
            // [port, Q3, ghost] the code disposed of the stream: the spec's `Free`
            proof {
                if ok {
                    couple::lemma_with_rx_twice(gm, x, r2, rf);
                    assert(qe::endpoint_step(c, g1, qe::with_rx(gm, x, rf), None, None, qe::Step::Free { id: x }));
                    couple::lemma_log_app(self.glog@.start(), c, self.glog@@, g1, qe::Step::Free { id: x }, qe::with_rx(gm, x, rf));
                }
            }
            proof { if ok { reveal(couple::coupled_ghost); couple::glog_rec(self.glog.borrow_mut(), self.grecvd.borrow_mut(), couple::app_rec(qe::Step::Free { id: x },
                qe::with_rx(gm, x, rf))); } } // [Q8-1] // [port, Q3, ghost]
        }

        // We don't buffer data on stopped streams, so issue flow control credit immediately
        let ghost rfin = if closed { rf } else { r2 };
        let r = Ok(self.add_read_credits(new_bytes));
        proof {
            if ok {
                if closed { assert(self.recv@ =~= s_a.recv@.remove(id)); }
                couple::lemma_rx_totals(gm, x, rfin);
                couple::lemma_rel_rx_update(s_a, *self, id, gm, c, rfin);
            }
        }
        r
    }

    /// Process incoming RESET_STREAM frame
    ///
    /// If successful, returns whether a `MAX_DATA` frame needs to be transmitted
    #[allow(unreachable_pub)] // fuzzing only
    #[verifier::rlimit(120)] // [port, Q3] the coupling's proof (passes at 60 alone); the cost is `wf_send`'s send-map quantifiers, instantiated per state version (coupling.md §8.3)
    pub fn received_reset(
        &mut self,
        frame: frame::ResetStream,
    ) -> (r: Result<ShouldTransmit, TransportError>)
        requires old(self).wf(), frame.spec_id().spec_value() < varint_bound(), // host contract (decoder): a `VarInt` id
        ensures
            self.wf(),
            // [Q3] one reception step (IOMatch: the frame handed in), then `Free` when the code disposes of a stopped
            // stream; the error iff the spec's. Premises D10 and D1 (coupling.md §6): the peer stays within the
            // MAX_STREAMS and the MAX_DATA we advertised
            ({
                let x = couple::sid(frame.spec_id());
                let f = qt::Frame::ResetStream { id: x, final_size: vi(frame.spec_final_offset()) as nat };
                old(self).coupled_live() && old(self).peer_id_ok(frame.spec_id())
                    && old(self).peer_credit_ok(x, vi(frame.spec_final_offset()) as nat)
                ==> self.coupled() && (self.logged_recv(old(self), f) || self.logged_recv_free(old(self), f, x))
                    && (r is Err <==> self.conn_err() is Some)
                    && (r matches Err(e) ==> self.conn_err() == Some(couple::err_v(e)))
            }),
            !old(self).coupled_live() ==> self.gsame(old(self)),
    {
        broadcast use couple::lemma_rel_format; // [StateMatch] `coupled` in the format <==> `rel`
        let frame::ResetStream {
            id,
            error_code,
            final_offset,
        } = frame;
        // [port, Q3, ghost] the step, logged first (coupling.md §4)
        let ghost live = old(self).coupled_live();
        let ghost x = couple::sid(id);
        let ghost fs = vi(final_offset) as nat;
        let ghost f = qt::Frame::ResetStream { id: x, final_size: fs };
        let ghost ok = live && old(self).peer_id_ok(id) && old(self).peer_credit_ok(x, fs);
        let ghost g0 = self.g();
        let ghost c = self.glog@.consts();
        let ghost g1 = couple::recv_post(c, g0, f);
        let ghost s_in = *self;
        let ghost gm = qe::open_remote(c, g0, x);
        let ghost r = qe::rx_of(gm, x);
        let ghost r1 = qe::Rx { hw: qe::max_nat(r.hw, fs), final_size: Some(fs), reset: true, consumed: fs, ..r };
        let ghost rf = qe::Rx { freed: true, ..r1 };
        proof {
            if live {
                Self::lemma_log_recv(*self, f);
                couple::lemma_recv_post_reset(*self, g0, c, id, fs);
                couple::lemma_rel_counters(*self, g0, c);
                lemma_stream_id_of_fields(id);
                couple::lemma_side_v(self.side, id.spec_initiator());
            }
        }
        proof { if live { reveal(couple::coupled_ghost); couple::glog_rec(self.glog.borrow_mut(), self.grecvd.borrow_mut(), couple::recv_rec(f, g1)); } } // [Q8-1] // [port, Q3, ghost]
        self.validate_receive_id(id).inspect_err(|_| {
            debug!("received illegal RESET_STREAM frame");
        })?;

        let ghost s_pre = *self;
        proof { couple::lemma_rel_code(s_in, s_pre, g0, c); }
        self.insert_remote(id);
        let ghost s_a = *self;
        proof {
            if ok {
                couple::lemma_rel_open_remote(s_in, s_pre, s_a, id, g0, c);
                couple::lemma_rel_counters(s_a, gm, c);
                couple::lemma_rel_rx_slot(s_a, gm, c, id);
            }
        }

        // [port, T3] `.map(..)` -> `match`, as in `received`
        let Some(rs) = (match self.recv.get_mut(&id) {
            Some(opt) => Some(get_or_insert_recv(opt, self.stream_receive_window)),
            None => None,
        })
        else {
            trace!("received RESET_STREAM on closed stream");
            proof { if ok { couple::lemma_rel_views(s_a, *self, g1, c); } } // [port, Q3]
            return Ok(ShouldTransmit(false));
        };

        proof {
            // [port, Q3] premise QR, read on the part the code resets (insert_remote kept an existing slot)
            if ok && s_in.recv@.contains_key(id) {
                assert(s_pre.recv@ == s_in.recv@);
                assert(s_a.recv@[id] == s_in.recv@[id]);
            }
            if ok && !s_in.recv@.contains_key(id) && s_a.recv@[id] is Some {
                // a new slot: a recycled part, fresh
                let jj = choose|jj: int| 0 <= jj < s_pre.free_recv@.len() && s_pre.free_recv@[jj] == s_a.recv@[id]->0;
                assert(couple::free_ok(s_in));
                assert(s_in.free_recv@[jj] == s_pre.free_recv@[jj]);
            }
        }
        // State transition
        if !rs.reset(
            error_code,
            final_offset,
            self.data_recvd,
            self.local_max_data,
        )? {
            // Redundant reset
            proof {
                if ok {
                    couple::lemma_rx_totals(gm, x, r1);
                    couple::lemma_rel_rx_update(s_a, *self, id, gm, c, r1);
                }
            }
            return Ok(ShouldTransmit(false));
        }
        let bytes_read = rs.assembler.bytes_read();
        let stopped = rs.stopped;
        let end = rs.end;
        // Stopped streams have already returned read credits up to their highest offset.
        let credited = if stopped { end } else { bytes_read };
        let ghost s_r = *self;
        if stopped {
            // Stopped streams should be disposed immediately on reset
            let ghost s0 = *self;
            let rs = self.recv.remove(&id).flatten().unwrap();
            proof { Self::lemma_recv_removed(s0, *self, id); }
            self.stream_recv_freed(id, rs);
            // [port, Q3, ghost] the code disposed of the stream: the spec's `Free`
            proof {
                if ok {
                    couple::lemma_with_rx_twice(gm, x, r1, rf);
                    assert(qe::endpoint_step(c, g1, qe::with_rx(gm, x, rf), None, None, qe::Step::Free { id: x }));
                    couple::lemma_log_app(self.glog@.start(), c, self.glog@@, g1, qe::Step::Free { id: x }, qe::with_rx(gm, x, rf));
                }
            }
            proof { if ok { reveal(couple::coupled_ghost); couple::glog_rec(self.glog.borrow_mut(), self.grecvd.borrow_mut(), couple::app_rec(qe::Step::Free { id: x },
                qe::with_rx(gm, x, rf))); } } // [Q8-1] // [port, Q3, ghost]
        } else {
            self.events.push_back(StreamEvent::Readable { id });
        }

        // Update connection-level flow control
        let ghost rfin = if stopped { rf } else { r1 };
        let r = Ok(if credited != final_offset.into_inner() {
            // credited is always <= end, so this won't underflow.
            self.data_recvd = self
                .data_recvd
                .saturating_add(u64::from(final_offset) - end);
            self.add_read_credits(u64::from(final_offset) - credited)
        } else {
            ShouldTransmit(false)
        });
        proof {
            if ok {
                if stopped { assert(self.recv@ =~= s_a.recv@.remove(id)); }
                couple::lemma_rx_totals(gm, x, rfin);
                couple::lemma_rel_rx_update(s_a, *self, id, gm, c, rfin);
            }
        }
        r
    }

    /// Process incoming `STOP_SENDING` frame
    #[allow(unreachable_pub)] // fuzzing only
    #[verifier::rlimit(30)] // [port, Q3] the coupling's proof (the receive parts' content clause made `rel` heavier)
    pub fn received_stop_sending(&mut self, id: StreamId, error_code: VarInt)
        requires old(self).wf(), id.spec_value() < varint_bound(), // host contract (decoder): a `VarInt` id
        ensures
            self.wf(),
            // [Q3] one reception step (IOMatch: the frame handed in). Host contract: `Connection` has already rejected
            // a STOP_SENDING for a receive-only stream and for an unopened local one (its two checks before this
            // call). Premise D10, which also excludes #2650 (coupling.md §6): the peer names none of its streams at
            // or above the MAX_STREAMS we advertised
            old(self).coupled_live() && old(self).stop_sending_checked(id) && old(self).peer_id_ok(id)
                ==> self.coupled_live() && self.logged_recv(old(self), qt::Frame::StopSending { id: couple::sid(id) }),
            !old(self).coupled_live() ==> self.gsame(old(self)),
    {
        broadcast use couple::lemma_rel_format; // [StateMatch] `coupled` in the format <==> `rel`
        // [port, Q3, ghost] the step, logged first (coupling.md §4)
        let ghost live = old(self).coupled_live();
        let ghost ok = live && old(self).stop_sending_checked(id) && old(self).peer_id_ok(id);
        let ghost f = qt::Frame::StopSending { id: couple::sid(id) };
        let ghost g0 = self.g();
        let ghost c = self.glog@.consts();
        let ghost g1 = couple::recv_post(c, g0, f);
        let ghost s_in = *self;
        let ghost gm = qe::open_remote(c, g0, couple::sid(id));
        let ghost t2 = qe::Tx { stop_rcvd: true, ..qe::tx_of(gm, couple::sid(id)) };
        proof { if live { Self::lemma_log_recv(*self, f); couple::lemma_recv_post_stop(*self, g0, c, id); } }
        proof { if live { reveal(couple::coupled_ghost); couple::glog_rec(self.glog.borrow_mut(), self.grecvd.borrow_mut(), couple::recv_rec(f, g1)); } } // [Q8-1] // [port, Q3, ghost]
        let ghost s_pre = *self;
        proof { couple::lemma_rel_code(s_in, s_pre, g0, c); }
        self.insert_remote(id);
        let ghost s_a = *self;
        proof {
            if ok {
                couple::lemma_rel_open_remote(s_in, s_pre, s_a, id, g0, c);
                // a freed send part: nothing changes in the code
                if !self.send@.contains_key(id) {
                    couple::lemma_rel_tx_slot(s_a, gm, c, id);
                    couple::lemma_rel_tx_update(s_a, s_a, id, gm, c, t2);
                }
            }
        }

        let max_send_data = self.max_send_data(id);
        let ghost s1 = *self;
        let Some(stream_opt) = self.send.get_mut(&id) else {
            proof { if ok { couple::lemma_rel_views(s_a, *self, couple::recv_post(c, g0, f), c); } } // [port, Q3]
            return;
        };
        // [port, Q2] the closure's specification (an annotation)
        let stream = stream_opt.get_or_insert_with(|| -> (r: Box<Send>)
            ensures r.wf(), r.state == SendState::Ready, r.pending.spec_buffered() == 0,
                r.max_data == vi(max_send_data), r.pending.spec_offset() == 0, r.pending.spec_unsent() == 0,
                r.stop_reason is None, forall|y: u64| !#[trigger] r.pending.spec_lost(y),
                    r.pending.spec_data() == Seq::<u8>::empty(), r.pending.spec_base() == 0,
        { Send::new(max_send_data) });

        if stream.try_stop(error_code) {
            self.events
                .push_back(StreamEvent::Stopped { id, error_code });
        }
        proof { lemma_map_sum_insert(s1.send@, buffered_fn(), id, self.send@[id]); }
        proof {
            if ok {
                couple::lemma_rel_tx_slot(s_a, gm, c, id);
                assert(couple::stop_marked(s_a.send@[id], *self.send@[id]->0, couple::init_credit(s_a, id)));
                couple::lemma_stop_marked(s_a.send@[id], *self.send@[id]->0, qe::tx_of(gm, couple::sid(id)),
                    couple::init_credit(s_a, id));
                couple::lemma_rel_tx_update(s_a, *self, id, gm, c, t2);
            }
        }
    }

    pub(crate) fn reset_acked(&mut self, id: StreamId)
        requires old(self).wf(),
        ensures self.wf(),
            // [Q3] no step: the spec keeps the reset part (its largest offset sent is its final size)
            old(self).coupled_live() ==> self.coupled_live() && self.gsame(old(self)),
    {
        let ghost live = old(self).coupled_live();
        let ghost s0 = *self;
        proof { if live { Self::lemma_live_same_forall(s0); } }
        match self.send.entry(id) {
            hash_map::Entry::Vacant(_) => {}
            hash_map::Entry::Occupied(e) => {
                // [port, Q2] the closure's specification (an annotation)
                if let Some(SendState::ResetSent) = e.get().as_ref().map(|s: &Box<Send>| -> (r: SendState)
                    ensures r == s.state,
                { s.state }) {
                    e.remove_entry();
                    proof {
                        lemma_map_sum_remove(s0.send@, buffered_fn(), id);
                        Self::lemma_send_removed(s0, *self, id);
                    }
                    self.stream_freed(id, StreamHalf::Send);
                    // [port, Q3] the reset part is freed: the spec keeps it
                    proof {
                        if live {
                            let g = s0.g();
                            Self::lemma_coupled_parts(s0);
                            couple::lemma_rel_tx_held(s0, g, s0.glog@.consts(), id);
                            couple::lemma_with_tx_same(g, couple::sid(id));
                            assert(self.send@ =~= s0.send@.remove(id));
                            couple::lemma_rel_tx_update(s0, *self, id, g, s0.glog@.consts(), qe::tx_of(g, couple::sid(id)));
                            Self::lemma_coupled_intro(*self);
                        }
                    }
                }
            }
        }
    }

    /// Whether any stream data is queued, regardless of control frames
    // [port, Q2, QT4] one call chain over the opaque pending queue (`iter().any(..)`), trusted: a `&self` query whose
    // answer no safety property depends on (it decides whether to build a packet)
    #[verifier::external_body]
    pub(crate) fn can_send_stream_data(&self) -> bool {
        // Reset streams may linger in the pending stream list, but will never produce stream frames
        self.pending.iter().any(|stream| {
            self.send
                .get(&stream.id)
                .and_then(|s| s.as_ref())
                .is_some_and(|s| !s.is_reset())
        })
    }

    /// Whether MAX_STREAM_DATA frames could be sent for stream `id`
    // [port, Q2, QT4] one call chain (`get(..).and_then(..).and_then(..).is_some_and(..)`), trusted: a `&self` query
    // whose answer no safety property depends on
    #[verifier::external_body]
    pub(crate) fn can_send_flow_control(&self, id: StreamId) -> bool {
        self.recv
            .get(&id)
            .and_then(|s| s.as_ref())
            .and_then(|s| s.as_open_recv())
            .is_some_and(|s| s.can_send_flow_control())
    }

    /// Whether a `DATA_BLOCKED` frame could be sent
    pub(crate) fn can_send_data_blocked(&self) -> bool {
        self.data_blocked_limit == Some(self.max_data)
    }

    /// Limit to send in a `STREAM_DATA_BLOCKED` frame for stream `id`, if one could be sent
    ///
    /// `None` if the stream is no longer writable, was stopped by the peer, or the peer has raised
    /// the limit since the frame was queued.
    pub(crate) fn stream_data_blocked_limit(&self, id: StreamId) -> (r: Option<u64>)
        requires self.wf(),
        ensures r matches Some(l) ==> l < varint_bound() && self.holds_send(id),
    {
        let stream = self.send.get(&id)?.as_ref()?;
        // [port, Q2] the closure's specification (an annotation)
        stream.data_blocked_limit.filter(|&limit: &u64| -> (b: bool)
            ensures b ==> limit == stream.max_data,
        {
            stream.is_writable() && stream.stop_reason.is_none() && limit == stream.max_data
        })
    }

    #[verifier::spinoff_prover] #[verifier::rlimit(40)] // [Q8-1, Q8-3] the log is read through its handle, and each frame goes through its send interface
    pub(in crate::ports::quinn::connection) fn write_control_frames(
        &mut self,
        buf: &mut Vec<u8>,
        pending: &mut Retransmits,
        retransmits: &mut ThinRetransmits,
        stats: &mut FrameStats,
        max_size: usize,
    )
        requires old(self).writing_ok(old(pending), old(stats)),
        ensures self.wf(),
            // [Q3] one `Emit` per RESET_STREAM, STOP_SENDING, MAX_DATA, MAX_STREAM_DATA and MAX_STREAMS written, given
            // that the host's queues hold only what the core queued or wrote (D20)
            old(self).coupled_live() && old(self).queues_ok(old(pending)) && old(self).stream_counts_ok()
                ==> self.coupled_live() && self.logged_emits_io(old(self), old(buf)@, buf@),
    {
        let ghost live = old(self).coupled_live() && old(self).queues_ok(old(pending)) && old(self).stream_counts_ok();
        let ghost mut erecs: Seq<ql::Rec> = Seq::empty(); // [port, Q3, ghost] the records written so far
        let ghost mut ws: Seq<(qt::Frame, Seq<u8>)> = Seq::empty(); // [port, Q3, ghost] the frames and their bytes
        proof {
            ql::lemma_grows_nil(self.glog@@);
            couple::lemma_ws_empty();
            assert(old(buf)@ + couple::wcat(ws) =~= buf@);
        }
        proof { crate::ports::quinn::frame::lemma_size_bounds(); }
        // RESET_STREAM
        while buf.len() + frame::ResetStream::SIZE_BOUND < max_size
            invariant self.wf(), self.rest_ok(pending, stats, 0), frame::ResetStream::SIZE_BOUND == 25,
                live == (old(self).coupled_live() && old(self).queues_ok(old(pending)) && old(self).stream_counts_ok()),
                self.max_remote == old(self).max_remote,
                live ==> self.coupled_live() && couple::queued_ok(self.g(), pending),
                live ==> ql::grows_by(old(self).glog@@, self.glog@@, erecs) && ql::no_recv(erecs),
                live ==> ql::rec_sends(erecs) == couple::wframes(ws) && couple::wires_ok(ws)
                    && buf@ == old(buf)@ + couple::wcat(ws),
                // [port, Q3] the section only reads the send parts (the map's view, as its own clause)
                self.send@ == old(self).send@,
                *self == (StreamsState { send: self.send, glog: self.glog, gsent: self.gsent, grecvd: self.grecvd, ..*old(self) }),
            decreases pending.reset_stream@.len(),
        {
            let ghost q0 = pending.reset_stream@;
            let Some((id, error_code)) = pending.reset_stream.pop() else {
                break;
            };
            let ghost s1 = *self;
            proof {
                if live {
                    Self::lemma_live_same_forall(s1);
                    assert(couple::reset_queued(s1.g(), q0[q0.len() - 1].0));
                    assert forall|j: int| 0 <= j < pending.reset_stream@.len()
                        implies couple::reset_queued(s1.g(), (#[trigger] pending.reset_stream@[j]).0) by {
                        assert(pending.reset_stream@[j] == q0[j]);
                    }
                }
            }
            // [port, T3] `.and_then(|s| s.as_mut())` -> the equivalent `match`, as in `received`
            let Some(stream) = (match self.send.get_mut(&id) {
                Some(s) => s.as_mut(),
                None => None,
            }) else {
                continue;
            };
            proof { Self::lemma_held_id_value(s1, id); }
            trace!(stream = %id, "RESET_STREAM");
            retransmits
                .get_or_create()
                .reset_stream
                .push((id, error_code));
            // [port, Q8-3] the frame, built where it was; `send_reset` writes it once its segment is recorded
            let rs = frame::ResetStream {
                id,
                error_code,
                final_offset: VarInt::try_from(stream.offset()).expect("impossibly large offset"),
            };
            // [port, Q3, ghost] the spec's `Emit(ResetStream)`, the bytes written as the final size
            let ghost f = qt::Frame::ResetStream { id: couple::sid(id),
                final_size: s1.send@[id]->0.pending.spec_offset() as nat };
            let ghost r = couple::emit_rec(f, s1.g());
            proof {
                if live {
                    Self::lemma_coupled_parts(s1);
                    couple::lemma_emit_reset(s1, s1.g(), s1.glog@.consts(), id);
                    couple::lemma_log_emit(s1.glog@.start(), s1.glog@.consts(), s1.glog@@, s1.g(), f, s1.g());
                    ql::lemma_grows_push(old(self).glog@@, s1.glog@@, erecs, r);
                }
            }
            proof { if live { reveal(couple::coupled_ghost); couple::glog_rec(self.glog.borrow_mut(), self.grecvd.borrow_mut(), r); } } // [Q8-1] // [port, Q3, ghost]
            proof { if live { lemma_sent_last(s1.glog@@, f, s1.g()); } }
            let ghost bb = buf@; // [port, Q3, ghost]
            send_reset(buf, rs, &mut self.gsent, Ghost(live), Ghost(self.glog@@), Ghost(f)); // [port, Q8-3, SR] `.encode(buf)`
            stats.reset_stream += 1;
            proof {
                if live {
                    // [Q8-2] after the send: the frame is in the send record, and the code is coupled to the spec endpoint again
                    erecs = erecs.push(r);
                    assert(self.send@ == s1.send@);
                    couple::lemma_rel_views(s1, *self, s1.g(), s1.glog@.consts());
                    Self::lemma_coupled_intro(*self);
                    let w = buf@.subrange(bb.len() as int, buf@.len() as int);
                    assert(buf@.subrange(0, bb.len() as int) =~= bb);
                    // the frame built: the stream's id, the bytes written as the final size
                    assert(crate::ports::quinn::support_specs::reset_enc(rs) == w);
                    assert(couple::wire_of(f, w));
                    couple::lemma_ws_step(old(buf)@, ws, bb, buf@, f);
                    ws = ws.push((f, w));
                }
            }
        }

        // STOP_SENDING
        while buf.len() + frame::StopSending::SIZE_BOUND < max_size
            invariant self.wf(), self.rest_ok(pending, stats, 1), frame::StopSending::SIZE_BOUND == 17,
                live ==> ql::rec_sends(erecs) == couple::wframes(ws) && couple::wires_ok(ws)
                    && buf@ == old(buf)@ + couple::wcat(ws),
                live == (old(self).coupled_live() && old(self).queues_ok(old(pending)) && old(self).stream_counts_ok()),
                self.max_remote == old(self).max_remote,
                live ==> self.coupled_live() && couple::queued_ok(self.g(), pending),
                live ==> ql::grows_by(old(self).glog@@, self.glog@@, erecs) && ql::no_recv(erecs),
            decreases pending.stop_sending@.len(),
        {
            let ghost q0 = pending.stop_sending@;
            let Some(frame) = pending.stop_sending.pop() else {
                break;
            };
            let ghost fid = frame.id;
            // We may need to transmit STOP_SENDING even for streams whose state we have discarded,
            // because we are able to discard local state for stopped streams immediately upon
            // receiving FIN, even if the peer still has arbitrarily large amounts of data to
            // (re)transmit due to loss or unconventional sending strategy. We could fine-tune this
            // a little by dropping the frame if we specifically know the stream's been reset by the
            // peer, but we discard that information as soon as the application consumes it, so it
            // can't be relied upon regardless.
            trace!(stream = %frame.id, "STOP_SENDING");
            let ghost fr = frame;
            // [port, Q3, ghost] the spec's `Emit(StopSending)`; [Q8-5] recorded before the frame is written
            let ghost s1 = *self;
            let ghost f = qt::Frame::StopSending { id: couple::sid(fid) };
            let ghost r = couple::emit_rec(f, s1.g());
            proof {
                if live {
                    assert(couple::stop_queued(s1.g(), q0[q0.len() - 1].id));
                    Self::lemma_coupled_parts(s1);
                    assert(qe::endpoint_step(s1.glog@.consts(), s1.g(), s1.g(), None, Some(f), qe::Step::Emit));
                    couple::lemma_log_emit(s1.glog@.start(), s1.glog@.consts(), s1.glog@@, s1.g(), f, s1.g());
                    ql::lemma_grows_push(old(self).glog@@, s1.glog@@, erecs, r);
                }
            }
            proof { if live { reveal(couple::coupled_ghost); couple::glog_rec(self.glog.borrow_mut(), self.grecvd.borrow_mut(), r); } } // [Q8-1] // [port, Q3, ghost]
            proof { if live { lemma_sent_last(s1.glog@@, f, s1.g()); } }
            let ghost bb = buf@; // [port, Q3, ghost]
            send_stop(buf, &frame, &mut self.gsent, Ghost(live), Ghost(self.glog@@), Ghost(f)); // [port, Q8-3, SR] `frame.encode(buf);`
            retransmits.get_or_create().stop_sending.push(frame);
            stats.stop_sending += 1;
            proof {
                if live {
                    // [Q8-2] after the send: the frame is in the send record, and the code is coupled to the spec endpoint again
                    erecs = erecs.push(r);
                    couple::lemma_rel_code(s1, *self, s1.g(), s1.glog@.consts());
                    Self::lemma_coupled_intro(*self);
                    let w = buf@.subrange(bb.len() as int, buf@.len() as int);
                    assert(buf@.subrange(0, bb.len() as int) =~= bb);
                    assert(w =~= crate::ports::quinn::support_specs::stop_enc(fr));
                    assert(couple::wire_of(f, w));
                    couple::lemma_ws_step(old(buf)@, ws, bb, buf@, f);
                    ws = ws.push((f, w));
                }
            }
        }

        // MAX_DATA
        if pending.max_data && buf.len() + 9 < max_size {
            pending.max_data = false;

            // `local_max_data` can grow bigger than `VarInt`.
            // For transmission inside QUIC frames we need to clamp it to the
            // maximum allowed `VarInt` size.
            let max = VarInt::try_from(self.local_max_data).unwrap_or(VarInt::MAX);
            let ghost s1 = *self;

            trace!(value = max.into_inner(), "MAX_DATA");
            if max > self.sent_max_data {
                // Record that a `MAX_DATA` announcing a certain window was sent. This will
                // suppress enqueuing further `MAX_DATA` frames unless either the previous
                // transmission was not acknowledged or the window further increased.
                self.sent_max_data = max;
            }

            retransmits.get_or_create().max_data = true;
            // [port, Q3, ghost] the spec's `Emit(MaxData)`; [Q8-5] recorded before the frame is written
            let ghost m = vi(max) as nat;
            let ghost f = qt::Frame::MaxData { max: m };
            let ghost post = qe::Endpoint { max_data: qe::max_nat(s1.g().max_data, m), ..s1.g() };
            let ghost r = couple::emit_rec(f, post);
            let ghost s2 = *self;
            proof {
                if live {
                    Self::lemma_coupled_parts(s1);
                    couple::lemma_rel_counters(s1, s1.g(), s1.glog@.consts());
                    // [D8, QW] the spec's policy: no credit past the window beyond what was consumed
                    assert(qe::endpoint_step(s1.glog@.consts(), s1.g(), post, None, Some(f), qe::Step::Emit));
                    couple::lemma_log_emit(s1.glog@.start(), s1.glog@.consts(), s1.glog@@, s1.g(), f, post);
                    ql::lemma_grows_push(old(self).glog@@, s1.glog@@, erecs, r);
                    couple::lemma_rel_max_data_sent(s1, s2, s1.g(), s1.glog@.consts(), m);
                }
            }
            proof { if live { reveal(couple::coupled_ghost); couple::glog_rec(self.glog.borrow_mut(), self.grecvd.borrow_mut(), r); } } // [Q8-1] // [port, Q3, ghost]
            proof { if live { lemma_sent_last(s1.glog@@, f, post); } }
            let ghost bb = buf@; // [port, Q3, ghost]
            send_max_data(buf, max, &mut self.gsent, Ghost(live), Ghost(self.glog@@), Ghost(f)); // [port, Q8-3, SR] `buf.write(frame::FrameType::MAX_DATA); buf.write(max);`
            stats.max_data += 1;
            proof {
                if live {
                    // [Q8-2] after the send: the frame is in the send record, and the code is coupled to the spec endpoint again
                    erecs = erecs.push(r);
                    couple::lemma_rel_code(s2, *self, post, s1.glog@.consts());
                    Self::lemma_coupled_intro(*self);
                    let w = buf@.subrange(bb.len() as int, buf@.len() as int);
                    assert(buf@.subrange(0, bb.len() as int) =~= bb);
                    assert(w =~= crate::ports::quinn::support_specs::var_enc(0x10)
                        + crate::ports::quinn::support_specs::var_enc(vi(max)));
                    assert(couple::wire_of(f, w));
                    couple::lemma_ws_step(old(buf)@, ws, bb, buf@, f);
                    ws = ws.push((f, w));
                }
            }
        }

        // MAX_STREAM_DATA
        while buf.len() + 17 < max_size
            invariant self.wf(), self.rest_ok(pending, stats, 3),
                live ==> ql::rec_sends(erecs) == couple::wframes(ws) && couple::wires_ok(ws)
                    && buf@ == old(buf)@ + couple::wcat(ws),
                live == (old(self).coupled_live() && old(self).queues_ok(old(pending)) && old(self).stream_counts_ok()),
                self.max_remote == old(self).max_remote,
                live ==> self.coupled_live(),
                live ==> ql::grows_by(old(self).glog@@, self.glog@@, erecs) && ql::no_recv(erecs),
            decreases pending.max_stream_data@.len(),
        {
            let Some(&id) = pending.max_stream_data.iter().next() else {
                break;
            };
            let ghost ids0 = pending.max_stream_data@;
            let ghost s1 = *self;
            proof {
                if live {
                    Self::lemma_live_same_forall(s1);
                    if s1.recv@.contains_key(id) { Self::lemma_live_rx_forall(s1, id); }
                }
            }
            pending.max_stream_data.remove(&id);
            proof { assert(ids0.contains(id)); }
            // [port, T3] `.and_then(|s| s.as_mut()).and_then(|s| s.as_open_recv_mut())` -> the equivalent `match`es
            let Some(rs) = (match self.recv.get_mut(&id) {
                Some(s) => match s.as_mut() {
                    Some(s) => s.as_open_recv_mut(),
                    None => None,
                },
                None => None,
            }) else {
                continue;
            };
            if !rs.can_send_flow_control() {
                continue;
            }
            retransmits.get_or_create().max_stream_data.insert(id);

            let (max, _) = rs.max_stream_data(self.stream_receive_window);
            rs.record_sent_max_stream_data(max);
            proof { Self::lemma_held_id_value(s1, id); }

            trace!(stream = %id, max = max, "MAX_STREAM_DATA");
            // [port, Q3, ghost] the spec's `Emit(MaxStreamData)`; [Q8-5] recorded before the frame is written
            let ghost x = couple::sid(id);
            let ghost r0 = qe::rx_of(s1.g(), x);
            let ghost r1 = qe::Rx { credit: qe::max_nat(r0.credit, max as nat), ..r0 };
            let ghost post = qe::with_rx(s1.g(), x, r1);
            let ghost f = qt::Frame::MaxStreamData { id: x, max: max as nat };
            let ghost r = couple::emit_rec(f, post);
            let ghost s2 = *self;
            proof {
                if live {
                    Self::lemma_coupled_parts(s1);
                    couple::lemma_rel_rx_held(s1, s1.g(), s1.glog@.consts(), id);
                    couple::lemma_rel_counters(s1, s1.g(), s1.glog@.consts());
                    assert(qe::endpoint_step(s1.glog@.consts(), s1.g(), post, None, Some(f), qe::Step::Emit));
                    couple::lemma_log_emit(s1.glog@.start(), s1.glog@.consts(), s1.glog@@, s1.g(), f, post);
                    ql::lemma_grows_push(old(self).glog@@, s1.glog@@, erecs, r);
                    couple::lemma_rx_totals(s1.g(), x, r1);
                    couple::lemma_rel_rx_update(s1, s2, id, s1.g(), s1.glog@.consts(), r1);
                }
            }
            proof { if live { reveal(couple::coupled_ghost); couple::glog_rec(self.glog.borrow_mut(), self.grecvd.borrow_mut(), r); } } // [Q8-1] // [port, Q3, ghost]
            proof { if live { lemma_sent_last(s1.glog@@, f, post); } }
            let ghost bb = buf@; // [port, Q3, ghost]
            send_max_stream_data(buf, id, max, &mut self.gsent, Ghost(live), Ghost(self.glog@@), Ghost(f)); // [port, Q8-3, SR] `buf.write(frame::FrameType::MAX_STREAM_DATA); buf.write(id); buf.write_var(max);`
            stats.max_stream_data += 1;
            proof {
                if live {
                    // [Q8-2] after the send: the frame is in the send record, and the code is coupled to the spec endpoint again
                    erecs = erecs.push(r);
                    couple::lemma_rel_code(s2, *self, post, s1.glog@.consts());
                    Self::lemma_coupled_intro(*self);
                    let w = buf@.subrange(bb.len() as int, buf@.len() as int);
                    assert(buf@.subrange(0, bb.len() as int) =~= bb);
                    assert(w =~= crate::ports::quinn::support_specs::var_enc(0x11)
                        + crate::ports::quinn::support_specs::var_enc(id.spec_value())
                        + crate::ports::quinn::support_specs::var_enc(max));
                    assert(couple::wire_of(f, w));
                    couple::lemma_ws_step(old(buf)@, ws, bb, buf@, f);
                    ws = ws.push((f, w));
                }
            }
        }

        // MAX_STREAMS
        for dir in it: Dir::iter()
            invariant
                self.wf(), self.rest_ok(pending, stats, 5), 0 <= it.index() <= 2,
                live ==> ql::rec_sends(erecs) == couple::wframes(ws) && couple::wires_ok(ws)
                    && buf@ == old(buf)@ + couple::wcat(ws),
                stats.max_streams_uni <= u64::MAX - 2 + it.index(), stats.max_streams_bidi <= u64::MAX - 2 + it.index(),
                live == (old(self).coupled_live() && old(self).queues_ok(old(pending)) && old(self).stream_counts_ok()),
                self.max_remote == old(self).max_remote,
                live ==> self.coupled_live(),
                live ==> ql::grows_by(old(self).glog@@, self.glog@@, erecs) && ql::no_recv(erecs),
        {
            // [port, T3] `if c { continue; } rest` -> `if !c { rest }` (Verus's `for` loops have no `continue`)
            if !(!pending.max_stream_id[dir as usize] || buf.len() + 9 >= max_size) {

            pending.max_stream_id[dir as usize] = false;
            retransmits.get_or_create().max_stream_id[dir as usize] = true;
            let ghost s1 = *self;
            self.sent_max_remote[dir as usize] = self.max_remote[dir as usize];
            trace!(
                value = self.max_remote[dir as usize],
                "MAX_STREAMS ({:?})", dir
            );
            proof { lemma_count_le(self.ids(), peer_of(self.side), dir, self.next_remote[dir as int] as nat); }
            // [port, Q3, ghost] the spec's `Emit(MaxStreams)`; [Q8-5] recorded before the frame is written
            let ghost d = couple::dir_v(dir);
            let ghost m = s1.max_remote[dir as int] as nat;
            let ghost f = qt::Frame::MaxStreams { dir: d, max: m };
            let ghost post = qe::Endpoint { remote_limit: s1.g().remote_limit.set(d,
                qe::max_nat(s1.g().remote_limit.get(d), m)), ..s1.g() };
            let ghost r = couple::emit_rec(f, post);
            let ghost s2 = *self;
            proof {
                if live {
                    Self::lemma_coupled_parts(s1);
                    // [D21] the count is at most 2^60
                    assert(qe::endpoint_step(s1.glog@.consts(), s1.g(), post, None, Some(f), qe::Step::Emit));
                    couple::lemma_log_emit(s1.glog@.start(), s1.glog@.consts(), s1.glog@@, s1.g(), f, post);
                    ql::lemma_grows_push(old(self).glog@@, s1.glog@@, erecs, r);
                    couple::lemma_rel_max_streams_sent(s1, s2, s1.g(), s1.glog@.consts(), dir);
                }
            }
            proof { if live { reveal(couple::coupled_ghost); couple::glog_rec(self.glog.borrow_mut(), self.grecvd.borrow_mut(), r); } } // [Q8-1] // [port, Q3, ghost]
            proof { if live { lemma_sent_last(s1.glog@@, f, post); } }
            let ghost bb = buf@; // [port, Q3, ghost]
            // [port, Q8-3, SR] `buf.write(match dir { Dir::Uni => frame::FrameType::MAX_STREAMS_UNI, Dir::Bi => frame::FrameType::MAX_STREAMS_BIDI });
            // buf.write_var(self.max_remote[dir as usize]);`
            send_max_streams(buf, dir, self.max_remote[dir as usize], &mut self.gsent, Ghost(live), Ghost(self.glog@@), Ghost(f));
            match dir {
                Dir::Uni => stats.max_streams_uni += 1,
                Dir::Bi => stats.max_streams_bidi += 1,
            }
            proof {
                if live {
                    // [Q8-2] after the send: the frame is in the send record, and the code is coupled to the spec endpoint again
                    erecs = erecs.push(r);
                    couple::lemma_rel_code(s2, *self, post, s1.glog@.consts());
                    Self::lemma_coupled_intro(*self);
                    let w = buf@.subrange(bb.len() as int, buf@.len() as int);
                    assert(buf@.subrange(0, bb.len() as int) =~= bb);
                    assert(w =~= crate::ports::quinn::support_specs::var_enc(if dir == Dir::Bi { 0x12u64 } else { 0x13u64 })
                        + crate::ports::quinn::support_specs::var_enc(m as u64));
                    assert(couple::wire_of(f, w));
                    couple::lemma_ws_step(old(buf)@, ws, bb, buf@, f);
                    ws = ws.push((f, w));
                }
            }
            }
        }

        proof { if live { assert((old(buf)@ + couple::wcat(ws)).is_prefix_of(buf@)) by {
            assert(buf@.subrange(0, buf@.len() as int) =~= buf@); } } }
        // STREAMS_BLOCKED
        for dir in it: Dir::iter()
            invariant
                self.wf(), self.rest_ok(pending, stats, 6), 0 <= it.index() <= 2,
                live ==> ql::rec_sends(erecs) == couple::wframes(ws) && couple::wires_ok(ws)
                    && (old(buf)@ + couple::wcat(ws)).is_prefix_of(buf@),
                stats.streams_blocked_uni <= u64::MAX - 2 + it.index(),
                stats.streams_blocked_bidi <= u64::MAX - 2 + it.index(),
                live == (old(self).coupled_live() && old(self).queues_ok(old(pending)) && old(self).stream_counts_ok()),
                self.max_remote == old(self).max_remote,
                live ==> self.coupled_live(),
                live ==> ql::grows_by(old(self).glog@@, self.glog@@, erecs) && ql::no_recv(erecs),
        {
            proof { if live { Self::lemma_live_same_forall(*self); } } // [port, Q3] the flags are not in the view
            if self.streams_blocked[dir as usize] {
                pending.streams_blocked[dir as usize] = true;
                self.streams_blocked[dir as usize] = false;
            }

            // [port, T3] `if c { continue; } rest` -> `if !c { rest }`
            if !(!pending.streams_blocked[dir as usize] || buf.len() + 9 >= max_size) {

            pending.streams_blocked[dir as usize] = false;
            retransmits.get_or_create().streams_blocked[dir as usize] = true;
            let limit = self.max[dir as usize];
            trace!(limit, "STREAMS_BLOCKED ({:?})", dir);
            let ghost bb = buf@; // [port, Q3, ghost]
            buf.write(match dir {
                Dir::Uni => frame::FrameType::STREAMS_BLOCKED_UNI,
                Dir::Bi => frame::FrameType::STREAMS_BLOCKED_BIDI,
            });
            buf.write_var(limit);
            // [port, Q3] a frame outside the stream layer, after the logged ones
            proof {
                if live {
                    assert(buf@.subrange(0, bb.len() as int) =~= bb);
                    couple::lemma_prefix_extend(old(buf)@ + couple::wcat(ws), bb, buf@);
                }
            }
            match dir {
                Dir::Uni => stats.streams_blocked_uni += 1,
                Dir::Bi => stats.streams_blocked_bidi += 1,
            }
            }
        }

        // DATA_BLOCKED
        if pending.data_blocked && buf.len() + 9 < max_size {
            pending.data_blocked = false;
            // The peer may have raised the limit since the frame was queued
            if self.can_send_data_blocked() {
                retransmits.get_or_create().data_blocked = true;
                trace!(limit = self.max_data, "DATA_BLOCKED");
                let ghost bb = buf@; // [port, Q3, ghost]
                buf.write(frame::FrameType::DATA_BLOCKED);
                buf.write_var(self.max_data);
                proof {
                    if live {
                        assert(buf@.subrange(0, bb.len() as int) =~= bb);
                        couple::lemma_prefix_extend(old(buf)@ + couple::wcat(ws), bb, buf@);
                    }
                }
                stats.data_blocked += 1;
            }
        }

        // STREAM_DATA_BLOCKED
        while buf.len() + 17 < max_size
            invariant self.wf(), self.rest_ok(pending, stats, 7),
                live ==> ql::rec_sends(erecs) == couple::wframes(ws) && couple::wires_ok(ws)
                    && (old(buf)@ + couple::wcat(ws)).is_prefix_of(buf@),
                live == (old(self).coupled_live() && old(self).queues_ok(old(pending)) && old(self).stream_counts_ok()),
                self.max_remote == old(self).max_remote,
                live ==> self.coupled_live(),
                live ==> ql::grows_by(old(self).glog@@, self.glog@@, erecs) && ql::no_recv(erecs),
            decreases pending.stream_data_blocked@.len(),
        {
            let Some(&id) = pending.stream_data_blocked.iter().next() else {
                break;
            };
            let ghost ids0 = pending.stream_data_blocked@;
            pending.stream_data_blocked.remove(&id);
            proof { assert(ids0.contains(id)); }
            let Some(limit) = self.stream_data_blocked_limit(id) else {
                continue;
            };
            proof { Self::lemma_held_id_value(*self, id); }
            retransmits.get_or_create().stream_data_blocked.insert(id);

            trace!(stream = %id, limit, "STREAM_DATA_BLOCKED");
            let ghost bb = buf@; // [port, Q3, ghost]
            buf.write(frame::FrameType::STREAM_DATA_BLOCKED);
            buf.write(id);
            buf.write_var(limit);
            proof {
                if live {
                    assert(buf@.subrange(0, bb.len() as int) =~= bb);
                    couple::lemma_prefix_extend(old(buf)@ + couple::wcat(ws), bb, buf@);
                }
            }
            stats.stream_data_blocked += 1;
        }
        proof {
            if live {
                assert(ql::grows_by(old(self).glog@@, self.glog@@, erecs));
                assert(couple::wframes(ws) == ql::rec_sends(erecs));
                // [A24] the records: the frames written, nothing received
                Self::lemma_coupled_parts(*old(self)); Self::lemma_coupled_parts(*self);
                couple::lemma_io_grows(old(self).glog@@, erecs);
                crate::protocol::ghost_log_io::lemma_sent_equal_as_is(old(self).gsent@@, self.gsent@@, ql::rec_sends(erecs));   // [8.6]
            }
        }
    }

    // [port, Q2] the scheduling loop's termination is not proved: it ends when the buffer fills or the (opaque)
    // pending queue empties; every other loop here is proved to terminate
    #[verifier::exec_allows_no_decreases_clause]
    #[verifier::spinoff_prover] #[verifier::rlimit(60)] // [port, Q3] the coupling's proof; [Q8-1] was 30: the log is read through its handle
    pub(crate) fn write_stream_frames(
        &mut self,
        buf: &mut Vec<u8>,
        max_buf_size: usize,
        fair: bool,
    ) -> StreamMetaVec
        requires old(self).wf(),
        ensures self.wf(),
            // [Q3] one `Emit(Stream)` per STREAM frame written; IOMatch: the bytes appended to `buf` are the frames'
            // encodings, each a header and the spec's bytes at its offsets
            old(self).coupled_live() ==> self.coupled_live() && self.logged_emits_io(old(self), old(buf)@, buf@),
    {
        let ghost live = old(self).coupled_live();
        let ghost mut erecs: Seq<ql::Rec> = Seq::empty(); // [port, Q3, ghost] the records written so far
        let ghost mut ws: Seq<(qt::Frame, Seq<u8>)> = Seq::empty(); // [port, Q3, ghost] the frames and their bytes
        proof {
            ql::lemma_grows_nil(self.glog@@);
            couple::lemma_ws_empty();
            assert(old(buf)@ + couple::wcat(ws) =~= buf@);
        }
        let mut stream_frames = StreamMetaVec::new();
        proof { crate::ports::quinn::frame::lemma_size_bounds(); }
        while buf.len() + frame::Stream::SIZE_BOUND < max_buf_size
            invariant self.wf(), frame::Stream::SIZE_BOUND == 25,
                live == old(self).coupled_live(),
                live ==> self.coupled_live(),
                live ==> ql::grows_by(old(self).glog@@, self.glog@@, erecs) && ql::no_recv(erecs),
                live ==> ql::rec_sends(erecs) == couple::wframes(ws) && couple::wires_ok(ws)
                    && buf@ == old(buf)@ + couple::wcat(ws),
        {
            // [port, Q3] the scheduling queue and the exits below change nothing in the view
            proof { if live { Self::lemma_live_same_forall(*self); } }
            if max_buf_size
                .checked_sub(buf.len() + frame::Stream::SIZE_BOUND)
                .is_none()
            {
                break;
            }

            // Pop the stream of the highest priority that currently has pending data
            // If the stream still has some pending data left after writing, it will be reinserted, otherwise not
            let Some(stream) = self.pending.pop() else {
                break;
            };

            let id = stream.id;

            let ghost s1 = *self;
            // [port, T3] `.and_then(|s| s.as_mut())` -> the equivalent `match`, as in `received`
            let Some(stream) = (match self.send.get_mut(&id) {
                Some(s) => s.as_mut(),
                None => None,
            }) else {
                // Stream was reset with pending data and the reset was acknowledged
                continue;
            };

            // Reset streams aren't removed from the pending list and still exist while the peer
            // hasn't acknowledged the reset, but should not generate STREAM frames, so we need to
            // check for them explicitly.
            if stream.is_reset() {
                continue;
            }

            // Now that we know the `StreamId`, we can better account for how many bytes
            // are required to encode it.
            proof { Self::lemma_held_id_value(s1, id); } // `id.into()` is `VarInt::from_u64_unchecked`
            // [port, Q3, ghost] the spec's bytes of the stream; the buffer holds them from its base on
            let ghost b0 = *stream;
            let ghost od = qe::tx_of(s1.g(), couple::sid(id)).out;
            proof {
                if live {
                    Self::lemma_coupled_parts(s1);
                    couple::lemma_rel_tx_held(s1, s1.g(), s1.glog@.consts(), id);
                    b0.pending.lemma_wf_bounds();
                }
            }
            let max_buf_size = max_buf_size - buf.len() - 1 - VarInt::size(id.into());
            let (offsets, encode_length) = stream.pending.poll_transmit(max_buf_size);
            let ghost (start, end) = (offsets.start, offsets.end);
            let fin = offsets.end == stream.pending.offset()
                && matches!(stream.state, SendState::DataSent { .. });
            if fin {
                stream.fin_pending = false;
            }

            if stream.is_pending() {
                // If the stream still has pending data, reinsert it, possibly with an updated priority value
                // Fairness with other streams is achieved by implementing round-robin scheduling,
                // so that the other streams will have a chance to write data
                // before we touch this stream again.
                if fair {
                    self.pending.push_pending(id, stream.priority);
                } else {
                    self.pending.reinsert_pending(id, stream.priority);
                }
            }

            let meta = frame::StreamMeta { id, offsets, fin };
            trace!(id = %meta.id, off = meta.offsets.start, len = meta.offsets.end - meta.offsets.start, fin = meta.fin, "STREAM");
            // [port, Q3, ghost] the spec's `Emit(Stream)`, [Q8-5] recorded before the frame's header is written: `poll_transmit` moved `unsent` to the larger of itself and
            // the range's end (what is queued for retransmission lies below it)
            let ghost x = couple::sid(id);
            let ghost t2 = couple::sent_tx(qe::tx_of(s1.g(), x), end);
            let ghost f = couple::stream_frame(s1.g(), id, start, end, fin);
            let ghost post = qe::with_tx(s1.g(), x, t2);
            let ghost r = couple::emit_rec(f, post);
            proof {
                if live {
                    Self::lemma_coupled_parts(s1);
                    couple::lemma_rel_tx_held(s1, s1.g(), s1.glog@.consts(), id);
                    couple::lemma_emit_stream(s1, s1.g(), s1.glog@.consts(), id, start, end, fin);
                    couple::lemma_log_emit(s1.glog@.start(), s1.glog@.consts(), s1.glog@@, s1.g(), f, post);
                    ql::lemma_grows_push(old(self).glog@@, s1.glog@@, erecs, r);
                }
            }
            // [Q8-5] the segment is recorded here (the log only; the stream is still borrowed for the copy below, so
            // the coupling of the code to the spec endpoint is restored after it)
            proof { if live { reveal(couple::coupled_ghost); couple::glog_rec(self.glog.borrow_mut(), self.grecvd.borrow_mut(), r); lemma_sent_last(s1.glog@@, f, post); } } // [Q8-1] // [port, Q3, ghost]
            let ghost bb = buf@; // [port, Q3, ghost]
            let ghost gm = meta;
            send_stream_meta(buf, &meta, encode_length, &mut self.gsent, Ghost(live), Ghost(self.glog@@), Ghost(f)); // [port, Q8-3, SR] `meta.encode(encode_length, buf);`
            let ghost bm = buf@;

            // The range might not be retrievable in a single `get` if it is
            // stored in noncontiguous fashion. Therefore this loop iterates
            // until the range is fully copied into the frame.
            let mut offsets = meta.offsets.clone();
            while offsets.start != offsets.end
                invariant
                    stream.pending.wf(), stream.pending.spec_base() <= offsets.start,
                    offsets.start <= offsets.end, offsets.end <= stream.pending.spec_offset(),
                    // [port, Q3] the buffer: the header, then the spec's bytes copied so far
                    offsets.end == end, start <= offsets.start,
                    live ==> buf@ == bm + od.subrange(start as int, offsets.start as int),
                    live ==> stream.pending.spec_data() == od.subrange(stream.pending.spec_base(), od.len() as int)
                        && od.len() == stream.pending.spec_offset(),
                decreases offsets.end - offsets.start,
            {
                let ghost o0 = offsets.start;
                let data = stream.pending.get(offsets.clone());
                offsets.start += data.len() as u64;
                buf.put_slice(data);
                proof {
                    if live {
                        let b = stream.pending.spec_base();
                        stream.pending.lemma_wf_bounds();
                        let sd = stream.pending.spec_data();
                        assert forall|i: int| 0 <= i < data@.len() implies data@[i] == od[o0 + i] by {
                            assert(data@[i] == sd[o0 - b + i]);
                            assert(sd[o0 - b + i] == od[b + (o0 - b + i)]);
                        }
                        assert(data@ =~= od.subrange(o0 as int, offsets.start as int));
                        assert(od.subrange(start as int, offsets.start as int)
                            =~= od.subrange(start as int, o0 as int) + data@);
                        assert(buf@ =~= bm + od.subrange(start as int, offsets.start as int));
                    }
                }
            }
            stream_frames.push(meta);
            proof { lemma_map_sum_insert(s1.send@, buffered_fn(), id, self.send@[id]); }
            // [port, Q3, ghost] the code's state after the transmission, with the log as before the segment (what `s2`
            // was when the segment was recorded here)
            let ghost s2 = StreamsState { glog: s1.glog, ..*self };
            proof { if live { couple::lemma_rel_tx_update(s1, s2, id, s1.g(), s1.glog@.consts(), t2); } }
            proof {
                if live {
                    erecs = erecs.push(r);
                    couple::lemma_rel_code(s2, *self, post, s1.glog@.consts());
                    Self::lemma_coupled_intro(*self);
                }
            }
            // [port, Q3] IOMatch: the frame's bytes, its header then its data
            proof {
                if live {
                    let w = buf@.subrange(bb.len() as int, buf@.len() as int);
                    assert(buf@.subrange(0, bb.len() as int) =~= bb);
                    assert(w =~= crate::ports::quinn::support_specs::meta_enc(gm, encode_length)
                        + od.subrange(start as int, end as int));
                    assert(couple::wire_of(f, w));
                    couple::lemma_ws_step(old(buf)@, ws, bb, buf@, f);
                    ws = ws.push((f, w));
                }
            }
        }
        proof {
            if live {
                assert(ql::grows_by(old(self).glog@@, self.glog@@, erecs));
                assert(couple::wframes(ws) == ql::rec_sends(erecs));
                // [A24] the records: the frames written, nothing received
                Self::lemma_coupled_parts(*old(self)); Self::lemma_coupled_parts(*self);
                couple::lemma_io_grows(old(self).glog@@, erecs);
                crate::protocol::ghost_log_io::lemma_sent_equal_as_is(old(self).gsent@@, self.gsent@@, ql::rec_sends(erecs));   // [8.6]
                assert((old(buf)@ + couple::wcat(ws)).is_prefix_of(buf@)) by {
                    assert(buf@.subrange(0, buf@.len() as int) =~= buf@);
                }
            }
        }

        stream_frames
    }

    pub(crate) fn received_ack_of(&mut self, frame: frame::StreamMeta)
        requires old(self).wf(), old(self).ack_ok(frame),
        ensures self.wf(),
            // [Q3] no step: the spec keeps every send part; the code's acknowledged bytes and a freed part are not in
            // the view (a freed part sent nothing past what was written)
            old(self).coupled_live() ==> self.coupled_live() && self.gsame(old(self)),
    {
        let ghost live = old(self).coupled_live();
        let ghost s0 = *self;
        proof {
            if live {
                Self::lemma_live_same_forall(s0);
                if s0.send@.contains_key(frame.id) {
                    Self::lemma_coupled_parts(s0);
                    couple::lemma_rel_tx_held(s0, s0.g(), s0.glog@.consts(), frame.id);
                    Self::lemma_live_tx_view_forall(s0, frame.id);
                }
            }
        }
        let mut entry = match self.send.entry(frame.id) {
            hash_map::Entry::Vacant(_) => return,
            hash_map::Entry::Occupied(e) => e,
        };

        let Some(stream) = entry.get_mut().as_mut() else {
            // Because we only call this after sending data on this stream,
            // this closure should be unreachable. If we did somehow screw that up,
            // then we might hit an underflow below with unpredictable effects down
            // the line. Best to short-circuit.
            return;
        };

        if stream.is_reset() {
            // We account for outstanding data on reset streams at time of reset
            return;
        }
        let id = frame.id;
        let buffered = stream.pending.buffered();
        let ghost b0 = *stream;
        let finished = stream.ack(frame);
        // [port, Q3] the acknowledged part keeps its view
        proof { if live { couple::lemma_ack_send_ok(*b0, **stream, qe::tx_of(s0.g(), couple::sid(id))); } }
        proof { lemma_map_sum_remove(s0.send@, buffered_fn(), id); }
        self.buffered_data -= buffered - stream.pending.buffered();
        if !finished {
            // The stream is unfinished or may still need retransmits
            proof { lemma_map_sum_insert(s0.send@, buffered_fn(), id, self.send@[id]); }
            return;
        }

        entry.remove_entry();
        proof { Self::lemma_send_removed(s0, *self, id); }
        self.stream_freed(id, StreamHalf::Send);
        self.events.push_back(StreamEvent::Finished { id });
        // [port, Q3] the part is freed: the spec keeps it, with nothing sent past what was written
        proof {
            if live {
                let g = s0.g();
                couple::lemma_with_tx_same(g, couple::sid(id));
                couple::lemma_send_part_le(*s0.send@[id]->0, qe::tx_of(g, couple::sid(id)));
                assert(self.send@ =~= s0.send@.remove(id));
                couple::lemma_rel_tx_update(s0, *self, id, g, s0.glog@.consts(), qe::tx_of(g, couple::sid(id)));
                Self::lemma_coupled_intro(*self);
            }
        }
    }

    pub(crate) fn retransmit(&mut self, frame: frame::StreamMeta)
        requires old(self).wf(), old(self).lost_ok(frame),
        ensures self.wf(),
            // [Q3] no step: a lost range was sent (the host's contract), so queueing it moves nothing in the view
            old(self).coupled_live() ==> self.coupled_live() && self.gsame(old(self)),
    {
        let ghost live = old(self).coupled_live();
        let ghost s0 = *self;
        proof {
            if live {
                Self::lemma_live_same_forall(s0);
                if s0.send@.contains_key(frame.id) {
                    Self::lemma_coupled_parts(s0);
                    couple::lemma_rel_tx_held(s0, s0.g(), s0.glog@.consts(), frame.id);
                    Self::lemma_live_tx_view_forall(s0, frame.id);
                }
            }
        }
        // [port, T3] `.and_then(|s| s.as_mut())` -> the equivalent `match`, as in `received`
        let Some(stream) = (match self.send.get_mut(&frame.id) {
            Some(s) => s.as_mut(),
            None => None,
        }) else {
            // Loss of data on a closed stream is a noop
            return;
        };
        if stream.is_reset() {
            return;
        }
        if !stream.is_pending() {
            self.pending.push_pending(frame.id, stream.priority);
        }
        stream.fin_pending |= frame.fin;
        stream.pending.retransmit(frame.offsets);
        proof { lemma_map_sum_insert(s0.send@, buffered_fn(), frame.id, self.send@[frame.id]); }
    }

    pub(crate) fn retransmit_all_for_0rtt(&mut self)
        requires old(self).wf(), old(self).zero_rtt_unacked(),
        ensures self.wf(),
            crate::protocol::ghost_log_io::sent_same(old(self).sent_rec(), self.sent_rec()), crate::protocol::ghost_log_io::recvd_same(old(self).recvd_rec(), self.recvd_rec()), // [A24] no I/O
    {
        for dir in Dir::iter()
            invariant self.wf(), self.zero_rtt_unacked(), self.next == old(self).next,
                self.gsent == old(self).gsent, self.grecvd == old(self).grecvd, // [A24]
        {
            for index in 0..self.next[dir as usize]
                invariant self.wf(), self.zero_rtt_unacked(), self.next == old(self).next,
                    self.gsent == old(self).gsent, self.grecvd == old(self).grecvd, // [A24]
            {
                let id = StreamId::new(Side::Client, dir, index);
                let ghost s1 = *self;
                // [port, T3] `let Some(stream) = .. else { continue; }` and `if .. { continue; }` as the equivalent
                // nested `if`s (Verus's `for` loops have no `continue`); `.and_then(|s| s.as_mut())` as the
                // equivalent `match`, as in `received`
                if let Some(stream) = (match self.send.get_mut(&id) {
                    Some(s) => s.as_mut(),
                    None => None,
                }) {
                    // Stream data can't be acked in 0-RTT, so we must not have sent anything on
                    // this stream (when it is fully acknowledged and owes no FIN)
                    if !(stream.pending.is_fully_acked() && !stream.fin_pending) {
                        if !stream.is_pending() {
                            self.pending.push_pending(id, stream.priority);
                        }
                        stream.pending.retransmit_all_for_0rtt();
                    }
                }
                proof { if s1.send@.contains_key(id) { lemma_map_sum_insert(s1.send@, buffered_fn(), id, self.send@[id]); } }
            }
        }
    }

    pub(crate) fn received_max_streams(
        &mut self,
        dir: Dir,
        count: u64,
    ) -> (r: Result<(), TransportError>)
        requires old(self).wf(),
        ensures
            self.wf(),
            // [Q3] one reception step (IOMatch: the frame handed in), the error iff the spec's
            old(self).coupled_live() ==> self.coupled()
                && self.logged_recv(old(self), qt::Frame::MaxStreams { dir: couple::dir_v(dir), max: count as nat })
                && (r is Err <==> self.conn_err() is Some) && (r matches Err(e) ==> self.conn_err() == Some(couple::err_v(e))),
            !old(self).coupled_live() ==> self.gsame(old(self)),
    {
        broadcast use couple::lemma_rel_format; // [StateMatch] `coupled` in the format <==> `rel`
        proof { crate::ports::quinn::lemma_max_stream_count(); }
        // [port, Q3, ghost] the step, logged first (coupling.md §4)
        let ghost live = old(self).coupled_live();
        let ghost f = qt::Frame::MaxStreams { dir: couple::dir_v(dir), max: count as nat };
        let ghost g1 = couple::recv_post(self.glog@.consts(), self.g(), f);
        let ghost s0 = *self;
        proof { if live { Self::lemma_log_recv(*self, f); } }
        proof { if live { reveal(couple::coupled_ghost); couple::glog_rec(self.glog.borrow_mut(), self.grecvd.borrow_mut(), couple::recv_rec(f, g1)); } } // [Q8-1] // [port, Q3, ghost]
        proof { if live { couple::lemma_recv_post_max_streams(s0.glog@.consts(), s0.g(), dir, count); } }
        if count > MAX_STREAM_COUNT {
            return Err(TransportError::FRAME_ENCODING_ERROR(
                "unrepresentable stream limit",
            ));
        }

        let current = &mut self.max[dir as usize];
        if count > *current {
            *current = count;
            self.streams_blocked[dir as usize] = false;
            self.events.push_back(StreamEvent::Available { dir });
        }

        proof { if live { couple::lemma_max_streams(s0, *self, s0.g(), s0.glog@.consts(), dir, count); } }
        Ok(())
    }

    /// Handle increase to connection-level flow control limit
    pub(crate) fn received_max_data(&mut self, n: VarInt)
        requires old(self).wf(),
        ensures
            self.wf(), self.same_but_max_data_log(old(self)),
            !old(self).coupled_live() ==> self.same_but_max_data(old(self)),
            // [Q3] one reception step (IOMatch: the frame handed in)
            old(self).coupled_live() ==> self.coupled_live()
                && self.logged_recv(old(self), qt::Frame::MaxData { max: vi(n) as nat }),
    {
        broadcast use couple::lemma_rel_format; // [StateMatch] `coupled` in the format <==> `rel`
        // [port, Q3, ghost] the step, logged first (coupling.md §4)
        let ghost live = old(self).coupled_live();
        let ghost f = qt::Frame::MaxData { max: vi(n) as nat };
        let ghost g1 = couple::recv_post(self.glog@.consts(), self.g(), f);
        let ghost s0 = *self;
        proof { if live { Self::lemma_log_recv(*self, f); } }
        proof { if live { reveal(couple::coupled_ghost); couple::glog_rec(self.glog.borrow_mut(), self.grecvd.borrow_mut(), couple::recv_rec(f, g1)); } } // [Q8-1] // [port, Q3, ghost]
        self.max_data = self.max_data.max(n.into());
        proof { if live { couple::lemma_max_data(s0, *self, s0.g(), s0.glog@.consts(), vi(n)); } }
    }

    #[verifier::rlimit(60)] // [port, Q3] the coupling's proof at five exits (30 exceeded in the crate merged with delta-rs, 2026-11-17)
    pub(crate) fn received_max_stream_data(
        &mut self,
        id: StreamId,
        offset: u64,
    ) -> (r: Result<(), TransportError>)
        requires
            old(self).wf(),
            // host contract (decoder): the id and the offset are `VarInt`s
            id.spec_value() < varint_bound(), offset < varint_bound(),
        ensures
            self.wf(),
            // [Q3] one reception step (IOMatch: the frame handed in), the error iff the spec's; premise D10
            // (coupling.md §6): the peer names none of its streams at or above the MAX_STREAMS we advertised
            old(self).coupled_live() && old(self).peer_id_ok(id) ==> self.coupled()
                && self.logged_recv(old(self), qt::Frame::MaxStreamData { id: couple::sid(id), max: offset as nat })
                && (r is Err <==> self.conn_err() is Some) && (r matches Err(e) ==> self.conn_err() == Some(couple::err_v(e))),
            !old(self).coupled_live() ==> self.gsame(old(self)),
    {
        broadcast use couple::lemma_rel_format; // [StateMatch] `coupled` in the format <==> `rel`
        // [port, Q3, ghost] the step, logged first (coupling.md §4)
        let ghost live = old(self).coupled_live();
        let ghost f = qt::Frame::MaxStreamData { id: couple::sid(id), max: offset as nat };
        let ghost premise = old(self).peer_id_ok(id);
        let ghost g0 = self.g();
        let ghost c = self.glog@.consts();
        let ghost g1 = couple::recv_post(c, g0, f);
        let ghost s_in = *self;
        let ghost gm = qe::open_remote(c, g0, couple::sid(id));
        let ghost t2 = qe::Tx { peer_credit: qe::max_nat(qe::tx_of(gm, couple::sid(id)).peer_credit, offset as nat),
            ..qe::tx_of(gm, couple::sid(id)) };
        proof { if live { Self::lemma_log_recv(*self, f); couple::lemma_recv_post_msd(*self, g0, c, id, offset); } }
        proof { if live { reveal(couple::coupled_ghost); couple::glog_rec(self.glog.borrow_mut(), self.grecvd.borrow_mut(), couple::recv_rec(f, g1)); } } // [Q8-1] // [port, Q3, ghost]
        if id.initiator() != self.side && id.dir() == Dir::Uni {
            debug!("got MAX_STREAM_DATA on recv-only {}", id);
            return Err(TransportError::STREAM_STATE_ERROR(
                "MAX_STREAM_DATA on recv-only stream",
            ));
        }
        if id.dir() == Dir::Bi {
            // Ensure we don't implicitly open more streams than permitted
            self.validate_receive_id(id).inspect_err(|_| {
                debug!("received illegal MAX_STREAM_DATA frame");
            })?;
        }

        let ghost s_pre = *self;
        proof { couple::lemma_rel_code(s_in, s_pre, g0, c); }
        self.insert_remote(id);
        let ghost s_a = *self;
        proof {
            if live && g1.closed is None {
                couple::lemma_rel_open_remote(s_in, s_pre, s_a, id, g0, c);
                couple::lemma_rel_tx_slot(s_a, gm, c, id);
            }
        }

        let write_limit = self.write_limit();
        let max_send_data = self.max_send_data(id);
        let ghost s1 = *self;
        if let Some(ss_opt) = self.send.get_mut(&id) {
            // [port, Q2] the closure's specification (an annotation)
            let ss = ss_opt.get_or_insert_with(|| -> (r: Box<Send>)
                ensures r.wf(), r.state == SendState::Ready, r.pending.spec_buffered() == 0,
                    r.max_data == vi(max_send_data), r.pending.spec_offset() == 0, r.pending.spec_unsent() == 0,
                    r.stop_reason is None, forall|y: u64| !#[trigger] r.pending.spec_lost(y),
                    r.pending.spec_data() == Seq::<u8>::empty(), r.pending.spec_base() == 0,
            { Send::new(max_send_data) });
            if ss.increase_max_data(offset) {
                if write_limit > 0 {
                    self.events.push_back(StreamEvent::Writable { id });
                } else if !ss.connection_blocked {
                    // The stream is still blocked on the connection flow control
                    // window. In order to get unblocked when the window relaxes
                    // it needs to be in the connection blocked list.
                    ss.connection_blocked = true;
                    proof {
                        assert forall|j: int| 0 <= j < self.connection_blocked@.len()
                            implies #[trigger] self.connection_blocked@[j] != id by {
                            assert(s1.cb_ok(s1.connection_blocked@[j]));
                        }
                    }
                    self.connection_blocked.push(id);
                }
            }
            proof { lemma_map_sum_insert(s1.send@, buffered_fn(), id, self.send@[id]); }
            proof {
                if live && g1.closed is None {
                    assert(couple::raised(s_a.send@[id], *self.send@[id]->0, couple::init_credit(s_a, id), offset));
                    couple::lemma_raised(s_a.send@[id], *self.send@[id]->0, qe::tx_of(gm, couple::sid(id)),
                        couple::init_credit(s_a, id), offset);
                }
            }
        } else if id.initiator() == self.side && self.is_local_unopened(id) {
            debug!("got MAX_STREAM_DATA on unopened {}", id);
            return Err(TransportError::STREAM_STATE_ERROR(
                "MAX_STREAM_DATA on unopened stream",
            ));
        }

        proof {
            // [port, Q3] the code's effect is the spec's: the streams opened, then the credit raised
            if live && g1.closed is None {
                couple::lemma_rel_tx_update(s_a, *self, id, gm, c, t2);
            }
        }
        Ok(())
    }

    /// Returns the maximum amount of data this is allowed to be written on the connection
    pub(crate) fn write_limit(&self) -> (r: u64)
        requires self.wf(),
        ensures
            r <= self.spec_max_data() - self.spec_data_sent(),
            r > 0 ==> self.spec_buffered_data() + r <= self.spec_send_window(),
            // [Q10, query] as a projection of the replay: within the connection-level credit the peer granted
            self.coupled_live() ==> r <= self.conn_credit_left(),
    {
        proof { if self.coupled_live() { Self::lemma_queries(*self); } }
        (self.max_data - self.data_sent)
            // `send_window` can be set after construction to something *less* than `buffered_data`
            .min(self.send_window.saturating_sub(self.buffered_data))
    }

    /// Yield stream events
    pub(crate) fn poll(&mut self) -> Option<StreamEvent>
        requires old(self).wf(),
        ensures self.wf(),
            // [Q3] no step (events, the `opened` flags and the blocked list are not in the view)
            old(self).coupled_live() ==> self.coupled_live() && self.gsame(old(self)),
    {
        let ghost live = old(self).coupled_live();
        proof { if live { Self::lemma_live_same_forall(*old(self)); } }
        // [port, T3] `Dir::iter().find(|&i| mem::replace(&mut self.opened[i as usize], false))` as the equivalent loop
        // (a closure cannot hold a mutable borrow of `self`): `&&` stops at the first flag found set, as `find` does
        let mut found = None;
        for i in Dir::iter()
            invariant old(self).wf(), *self == (StreamsState { opened: self.opened, ..*old(self) }),
        {
            if found.is_none() && mem::replace(&mut self.opened[i as usize], false) {
                found = Some(i);
            }
        }
        if let Some(dir) = found {
            return Some(StreamEvent::Opened { dir });
        }

        if self.write_limit() > 0 {
            // [port, Q3, ghost] the state at the loop head (the `pop` in the header changes only the list)
            let ghost mut pre = *self;
            while let Some(id) = self.connection_blocked.pop()
                invariant
                    self.wf(), live == old(self).coupled_live(),
                    live ==> pre.coupled_live() && pre.wf() && pre.gsame(old(self)),
                    // (the send map as its own clause: the `continue` exit is proved only that way)
                    live ==> self.send@ == pre.send@,
                    live ==> *self == (StreamsState { connection_blocked: self.connection_blocked, send: self.send, ..pre }),
                decreases self.connection_blocked@.len(),
            {
                let ghost s1 = *self;
                proof {
                    if live {
                        Self::lemma_live_same_forall(pre);
                        if s1.send@.contains_key(id) {
                            Self::lemma_coupled_parts(pre);
                            couple::lemma_rel_tx_held(pre, pre.g(), pre.glog@.consts(), id);
                            Self::lemma_live_tx_view_forall(pre, id);
                        }
                    }
                }
                // [port, T3] `.and_then(|s| s.as_mut())` -> the equivalent `match`, as in `received`
                let Some(stream) = (match self.send.get_mut(&id) {
                    Some(s) => s.as_mut(),
                    None => None,
                }) else {
                    continue;
                };

                debug_assert!(stream.connection_blocked);
                stream.connection_blocked = false;

                // If it's no longer sensible to write to a stream (even to detect an error) then don't
                // report it.
                if stream.is_writable() && stream.max_data > stream.offset() {
                    proof { lemma_map_sum_insert(s1.send@, buffered_fn(), id, self.send@[id]); }
                    return Some(StreamEvent::Writable { id });
                }
                proof {
                    lemma_map_sum_insert(s1.send@, buffered_fn(), id, self.send@[id]);
                    if live { pre = *self; } // [port, Q3, ghost]
                }
            }
            proof { if live { Self::lemma_live_same_forall(pre); } }
        }

        self.events.pop_front()
    }

    /// Queues MAX_STREAM_ID frames in `pending` if needed
    ///
    /// Returns whether any frames were queued.
    pub(crate) fn queue_max_stream_id(&mut self, pending: &mut Retransmits) -> bool
        requires old(self).queue_ok(),
        ensures *self == *old(self),
    {
        let mut queued = false;
        for dir in Dir::iter()
            invariant old(self).queue_ok(), *self == *old(self),
        {
            let diff = self.max_remote[dir as usize] - self.sent_max_remote[dir as usize];
            // To reduce traffic, only announce updates if at least 1/8 of the flow control window
            // has been consumed.
            if diff > self.max_concurrent_remote_count[dir as usize] / 8 {
                pending.max_stream_id[dir as usize] = true;
                queued = true;
            }
        }
        queued
    }

    /// Check for errors entailed by the peer's use of `id` as a send stream
    fn validate_receive_id(&mut self, id: StreamId) -> (r: Result<(), TransportError>)
        ensures
            *self == *old(self),
            r is Ok ==> (id.spec_initiator() != self.side ==> id.spec_index() < self.max_remote[id.spec_dir() as int]),
            r is Ok ==> (id.spec_initiator() == self.side ==> id.spec_dir() == Dir::Bi
                && id.spec_index() < self.next[Dir::Bi as int]),
            // [port, Q3] exactly, and which error
            r is Ok <== (if id.spec_initiator() == self.side { id.spec_dir() == Dir::Bi
                && id.spec_index() < self.next[Dir::Bi as int] } else {
                id.spec_index() < self.max_remote[id.spec_dir() as int] }),
            r matches Err(e) ==> te_code(e) == (if id.spec_initiator() == self.side { 0x5u64 } else { 0x4u64 }),
    {
        if self.side == id.initiator() {
            match id.dir() {
                Dir::Uni => {
                    return Err(TransportError::STREAM_STATE_ERROR(
                        "illegal operation on send-only stream",
                    ));
                }
                Dir::Bi if id.index() >= self.next[Dir::Bi as usize] => {
                    return Err(TransportError::STREAM_STATE_ERROR(
                        "operation on unopened stream",
                    ));
                }
                Dir::Bi => {}
            };
        } else {
            let limit = self.max_remote[id.dir() as usize];
            if id.index() >= limit {
                return Err(TransportError::STREAM_LIMIT_ERROR(""));
            }
        }
        Ok(())
    }

    /// Whether a locally initiated stream has never been open
    pub(crate) fn is_local_unopened(&self, id: StreamId) -> (r: bool)
        ensures r == (id.spec_index() >= self.spec_next(id.spec_dir())),
    {
        id.index() >= self.next[id.dir() as usize]
    }

    pub(crate) fn set_max_concurrent(&mut self, dir: Dir, count: VarInt)
        requires
            old(self).wf(),
            vi(count) <= stream_count_bound(), // configuration contract (RFC 9000 §4.6)
        ensures self.wf(),
            // [Q3] no step (the internal stream limit is not in the view)
            old(self).coupled_live() ==> self.coupled_live() && self.gsame(old(self)),
    {
        proof { if old(self).coupled_live() { Self::lemma_live_same_forall(*old(self)); } }
        self.flow_control_adjusted = true;
        self.max_concurrent_remote_count[dir as usize] = count.into();
        self.ensure_remote_streams(dir);
    }

    pub(crate) fn max_concurrent(&self, dir: Dir) -> u64 {
        self.allocated_remote_count[dir as usize]
    }

    pub(crate) fn set_send_window(&mut self, send_window: u64)
        requires old(self).wf(),
        ensures self.wf(),
            // [Q3] no step (the send window is not in the view)
            old(self).coupled_live() ==> self.coupled_live() && self.gsame(old(self)),
    {
        proof { if old(self).coupled_live() { Self::lemma_live_same_forall(*old(self)); } }
        self.send_window = send_window;
    }

    /// Set the receive_window and returns whether the receive_window has been
    /// expanded or shrunk: true if expanded, false if shrunk.
    pub(crate) fn set_receive_window(&mut self, receive_window: VarInt) -> (r: bool)
        requires old(self).wf(),
        ensures self.wf(), self.spec_local_max_data() >= old(self).spec_local_max_data(),
            // [Q3] the spec's `SetWindow` (finding Q9 fixed: F-Q9)
            old(self).coupled_live() ==> self.coupled_live()
                && self.logged_app(old(self), qe::Step::SetWindow { window: vi(receive_window) as nat }),
    {
        let ghost live = old(self).coupled_live();
        let ghost s0 = *self;
        let receive_window = receive_window.into();
        let mut expanded = false;
        if receive_window > self.receive_window {
            // [port, F-Q9] fix for finding Q9: the growth pays the shrink debt first, as reads do
            // (`add_read_credits`), and only the rest raises the credit. Upstream adds the whole growth, so shrinking
            // then growing the window raises the credit with nothing read.
            let grow = receive_window - self.receive_window;
            if grow > self.receive_window_shrink_debt {
                self.local_max_data = self
                    .local_max_data
                    .saturating_add(grow - self.receive_window_shrink_debt);
                self.receive_window_shrink_debt = 0;
            } else {
                self.receive_window_shrink_debt -= grow;
            }
            expanded = true;
        } else {
            let diff = self.receive_window - receive_window;
            self.receive_window_shrink_debt = self.receive_window_shrink_debt.saturating_add(diff);
        }
        self.receive_window = receive_window;
        // [port, Q3, ghost] the spec's `SetWindow`
        let ghost step = qe::Step::SetWindow { window: receive_window as nat };
        let ghost post = couple::window_post(s0.g(), receive_window as nat);
        let ghost s2 = *self;
        proof {
            if live {
                Self::lemma_coupled_parts(s0);
                couple::lemma_rel_counters(s0, s0.g(), s0.glog@.consts());
                couple::lemma_rel_window(s0, s2, s0.g(), s0.glog@.consts());
                assert(qe::endpoint_step(s0.glog@.consts(), s0.g(), post, None, None, step));
                couple::lemma_log_app(s0.glog@.start(), s0.glog@.consts(), s0.glog@@, s0.g(), step, post);
            }
        }
        proof { if live { reveal(couple::coupled_ghost); couple::glog_rec(self.glog.borrow_mut(), self.grecvd.borrow_mut(), couple::app_rec(step, post)); } } // [Q8-1] // [port, Q3, ghost]
        proof {
            if live {
                couple::lemma_rel_code(s2, *self, post, s0.glog@.consts());
                Self::lemma_coupled_intro(*self);
            }
        }
        expanded
    }

    /// Allocate state for a locally-initiated stream
    pub(super) fn insert_local(&mut self, id: StreamId)
        requires
            old(self).wf(), id.spec_initiator() == old(self).side,
            id.spec_index() < old(self).next[id.spec_dir() as int],
            !old(self).send@.contains_key(id), !old(self).recv@.contains_key(id),
        ensures
            *self == (StreamsState { send: self.send, recv: self.recv, free_recv: self.free_recv, ..*old(self) }),
            self.send@ == old(self).send@.insert(id, None),
            self.free_recv@.len() <= old(self).free_recv@.len(),
            forall|i: int| 0 <= i < self.free_recv@.len() ==> #[trigger] self.free_recv@[i] == old(self).free_recv@[i],
            id.spec_dir() == Dir::Bi ==> self.recv@ == old(self).recv@.insert(id, self.recv@[id])
                && (self.recv@[id] matches Some(sr) ==> sr is Free && slot_ok(sr, old(self).stream_receive_window)),
            id.spec_dir() == Dir::Uni ==> self.recv@ == old(self).recv@,
            // [port, Q3] a receive part, if any, is a recycled one
            id.spec_dir() == Dir::Bi ==> (self.recv@[id] matches Some(sr) ==> old(self).free_recv@.contains(sr)),
    {
        debug_assert_eq!(id.initiator(), self.side);
        assert!(self.send.insert(id, None).is_none());
        if id.dir() == Dir::Bi {
            let ghost fr0 = self.free_recv@;
            proof { if fr0.len() > 0 { assert(fr0.contains(fr0[fr0.len() - 1])); } }
            let recv = self.free_recv.pop();
            assert!(self.recv.insert(id, recv).is_none());
        }
    }

    /// Allocate state for remotely-initiated streams up to and including `id`
    ///
    /// A frame for index N implicitly opens `0..N`, so the skipped indices need slots too.
    fn insert_remote(&mut self, id: StreamId)
        requires old(self).wf(), id.spec_value() < varint_bound(),
        ensures
            self.wf(), self.data_recvd == old(self).data_recvd, self.local_max_data == old(self).local_max_data,
            self.stream_receive_window == old(self).stream_receive_window, self.side == old(self).side,
            // [port, Q3] the effect, for the coupling (the spec's `open_remote`)
            self.gsame(old(self)), old(self).remote_opened_by(*self, id),
            self.next == old(self).next, self.max_remote == old(self).max_remote,
            self.sent_max_remote == old(self).sent_max_remote, self.max == old(self).max,
            old(self).recv@.contains_key(id) ==> self.recv@.contains_key(id) && self.recv@[id] == old(self).recv@[id],
            !old(self).recv@.contains_key(id) && self.recv@.contains_key(id) ==> self.recv@[id] is None
                || old(self).free_recv@.contains(self.recv@[id]->0),
    {
        proof { reveal(StreamsState::remote_opened_by); }
        let dir_idx = id.dir() as usize;

        if id.initiator() == self.side
            // STREAM/RESET_STREAM/MAX_STREAM_DATA enforce this in `validate_receive_id`, but
            // STOP_SENDING does not
            || id.index() >= self.max_remote[dir_idx]
            || id.index() < self.next_remote[dir_idx]
        {
            return;
        }

        let ghost d = id.spec_dir();
        let ghost peer = peer_of(self.side);
        let ghost n0 = self.next_remote[dir_idx as int];
        let ghost s0 = *self;
        proof { lemma_stream_id_of_fields(id); }
        for i in self.next_remote[dir_idx]..=id.index()
            invariant
                dir_idx == d as int, d == id.spec_dir(), peer == peer_of(self.side), n0 == s0.next_remote[d as int],
                n0 <= id.spec_index(), id.spec_index() < stream_count_bound(), id.spec_index() < s0.max_remote[d as int],
                id.spec_initiator() != s0.side,
                s0.wf(), s0 == *old(self),
                *self == (StreamsState { recv: self.recv, send: self.send, free_recv: self.free_recv, ..s0 }),
                forall|x: StreamId| #[trigger] self.recv@.contains_key(x) <==> (s0.recv@.contains_key(x)
                    || (x.spec_initiator() == peer && x.spec_dir() == d && n0 <= x.spec_index() < i)),
                forall|x: StreamId| #[trigger] self.send@.contains_key(x) <==> (s0.send@.contains_key(x)
                    || (d == Dir::Bi && x.spec_initiator() == peer && x.spec_dir() == d && n0 <= x.spec_index() < i)),
                forall|x: StreamId| s0.recv@.contains_key(x) ==> #[trigger] self.recv@[x] == s0.recv@[x],
                forall|x: StreamId| s0.send@.contains_key(x) ==> #[trigger] self.send@[x] == s0.send@[x],
                forall|x: StreamId| #[trigger] self.send@.contains_key(x) && !s0.send@.contains_key(x)
                    ==> self.send@[x] is None,
                map_sum(self.send@, buffered_fn()) == map_sum(s0.send@, buffered_fn()),
                forall|x: StreamId| #[trigger] self.recv@.contains_key(x) && self.recv@[x] is Some
                    ==> slot_ok(self.recv@[x]->0, self.stream_receive_window),
                forall|j: int| 0 <= j < self.free_recv@.len() ==> (#[trigger] self.free_recv@[j]) is Free
                    && slot_ok(self.free_recv@[j], self.stream_receive_window),
                // [port, Q3] the new receive slots are empty or recycled parts; the free list shrinks from its end
                forall|x: StreamId| #[trigger] self.recv@.contains_key(x) && !s0.recv@.contains_key(x)
                    ==> self.recv@[x] is None || s0.free_recv@.contains(self.recv@[x]->0),
                self.free_recv@.len() <= s0.free_recv@.len(),
                forall|j: int| 0 <= j < self.free_recv@.len() ==> #[trigger] self.free_recv@[j] == s0.free_recv@[j],
        {
            let tid = StreamId::new(!self.side, id.dir(), i);
            proof {
                lemma_spec_new_fields(peer, d, i);
                assert forall|x: StreamId| x.spec_initiator() == peer && x.spec_dir() == d && x.spec_index() == i
                    implies x == tid by { lemma_stream_id_of_fields(x); }
                if s0.recv@.contains_key(tid) { assert(s0.id_ok(tid)); }
                if s0.send@.contains_key(tid) { assert(s0.id_ok(tid)); }
            }
            let ghost fr0 = self.free_recv@;
            let recv = self.free_recv.pop();
            proof {
                if fr0.len() > 0 {
                    assert(fr0.contains(fr0[fr0.len() - 1]));
                    assert(s0.free_recv@.contains(fr0[fr0.len() - 1])) by { assert(s0.free_recv@[fr0.len() - 1] == fr0[fr0.len() - 1]); }
                }
            }
            assert!(self.recv.insert(tid, recv).is_none());
            let ghost send0 = self.send@;
            if id.dir() == Dir::Bi {
                assert!(self.send.insert(tid, None).is_none());
                proof { lemma_map_sum_insert(send0, buffered_fn(), tid, None); }
            }
        }
        self.next_remote[dir_idx] = id.index() + 1;
        self.opened[dir_idx] = true;
        proof {
            let u0 = s0.ids();
            let u1 = self.ids();
            let n1 = (id.spec_index() + 1) as nat;
            assert forall|x: StreamId| #[trigger] self.recv@.contains_key(x) implies self.id_ok(x) by {
                if s0.recv@.contains_key(x) { assert(s0.id_ok(x)); }
            }
            assert forall|x: StreamId| #[trigger] self.send@.contains_key(x) implies self.id_ok(x)
                && !(x.spec_initiator() != self.side && x.spec_dir() == Dir::Uni) by {
                if s0.send@.contains_key(x) { assert(s0.id_ok(x)); }
            }
            assert forall|e: Dir, j: u64| (j as nat) < s0.next_remote[e as int]
                implies (u0.contains(#[trigger] StreamId::spec_new(peer, e, j))
                    == u1.contains(StreamId::spec_new(peer, e, j))) by {
                lemma_spec_new_fields(peer, e, j);
            }
            assert forall|j: u64| (n0 as nat) <= (j as nat) < n1
                implies u1.contains(#[trigger] StreamId::spec_new(peer, d, j)) by {
                lemma_spec_new_fields(peer, d, j);
            }
            lemma_count_extend(u0, u1, peer, d, n0 as nat, n1);
            // the send count: the ids inserted are the peer's, at or above `next_remote` (so not yet accepted)
            let v0 = s0.send@.dom();
            let v1 = self.send@.dom();
            assert forall|e: Dir, j: u64| (j as nat) < self.next[e as int]
                implies (v0.contains(#[trigger] StreamId::spec_new(self.side, e, j))
                    == v1.contains(StreamId::spec_new(self.side, e, j))) by {
                lemma_spec_new_fields(self.side, e, j);
            }
            assert forall|j: u64| (j as nat) < self.next_reported_remote[Dir::Bi as int]
                implies (v0.contains(#[trigger] StreamId::spec_new(peer, Dir::Bi, j))
                    == v1.contains(StreamId::spec_new(peer, Dir::Bi, j))) by {
                lemma_spec_new_fields(peer, Dir::Bi, j);
            }
            lemma_count_frame(v0, v1, self.side, Dir::Bi, self.next[Dir::Bi as int] as nat);
            lemma_count_frame(v0, v1, self.side, Dir::Uni, self.next[Dir::Uni as int] as nat);
            lemma_count_frame(v0, v1, peer, Dir::Bi, self.next_reported_remote[Dir::Bi as int] as nat);
            if d == Dir::Bi {
                lemma_count_frame(u0, u1, peer, Dir::Uni, s0.next_remote[Dir::Uni as int] as nat);
            } else {
                lemma_count_frame(u0, u1, peer, Dir::Bi, s0.next_remote[Dir::Bi as int] as nat);
            }
        }
    }

    /// Adds credits to the connection flow control window
    ///
    /// Returns whether a `MAX_DATA` frame should be enqueued as soon as possible.
    /// This will only be the case if the window update would is significant
    /// enough. As soon as a window update with a `MAX_DATA` frame has been
    /// queued, the [`Recv::record_sent_max_stream_data`] function should be called to
    /// suppress sending further updates until the window increases significantly
    /// again.
    pub(super) fn add_read_credits(&mut self, credits: u64) -> (r: ShouldTransmit)
        requires old(self).wf(),
        ensures
            self.wf(), self.spec_local_max_data() >= old(self).spec_local_max_data(),
            self.spec_data_recvd() == old(self).spec_data_recvd(), self.spec_recv() == old(self).spec_recv(),
            self.spec_free_recv() == old(self).spec_free_recv(), self.spec_window() == old(self).spec_window(),
            // [port, Q3] the credit: past the shrink debt it raises the limit (saturating), else it pays the debt
            *self == (StreamsState { local_max_data: self.local_max_data,
                receive_window_shrink_debt: self.receive_window_shrink_debt, ..*old(self) }),
            credits > old(self).receive_window_shrink_debt ==> self.receive_window_shrink_debt == 0
                && self.local_max_data <= old(self).local_max_data + credits - old(self).receive_window_shrink_debt,
            credits <= old(self).receive_window_shrink_debt ==> self.local_max_data == old(self).local_max_data
                && self.receive_window_shrink_debt == old(self).receive_window_shrink_debt - credits,
    {
        if credits > self.receive_window_shrink_debt {
            let net_credits = credits - self.receive_window_shrink_debt;
            self.local_max_data = self.local_max_data.saturating_add(net_credits);
            self.receive_window_shrink_debt = 0;
        } else {
            self.receive_window_shrink_debt -= credits;
        }

        if self.local_max_data > VarInt::MAX.into_inner() {
            return ShouldTransmit(false);
        }

        // Only announce a window update if it's significant enough
        // to make it worthwhile sending a MAX_DATA frame.
        // We use a fraction of the configured connection receive window to make
        // the decision, to accommodate for connection using bigger windows requiring
        // less updates.
        let diff = self.local_max_data - self.sent_max_data.into_inner();
        ShouldTransmit(diff >= (self.receive_window / 8))
    }

    /// Update counters for removal of a stream
    pub(super) fn stream_freed(&mut self, id: StreamId, half: StreamHalf)
        requires old(self).wf_freeing(id, half),
        ensures
            self.wf(), self.spec_data_recvd() == old(self).spec_data_recvd(),
            self.spec_local_max_data() == old(self).spec_local_max_data(), self.spec_recv() == old(self).spec_recv(),
            self.spec_free_recv() == old(self).spec_free_recv(), self.spec_window() == old(self).spec_window(),
            // [port, Q3] the counts only
            *self == (StreamsState { allocated_remote_count: self.allocated_remote_count, max_remote: self.max_remote,
                send_streams: self.send_streams, ..*old(self) }),
    {
        proof {
            let u = self.ids();
            let peer = peer_of(self.side);
            lemma_count_insert(u, id, peer, Dir::Bi, self.next_remote[Dir::Bi as int] as nat);
            lemma_count_insert(u, id, peer, Dir::Uni, self.next_remote[Dir::Uni as int] as nat);
            lemma_count_le(u, peer, Dir::Bi, self.next_remote[Dir::Bi as int] as nat);
            lemma_count_le(u, peer, Dir::Uni, self.next_remote[Dir::Uni as int] as nat);
            let v = self.send@.dom();
            lemma_count_insert(v, id, self.side, Dir::Bi, self.next[Dir::Bi as int] as nat);
            lemma_count_insert(v, id, self.side, Dir::Uni, self.next[Dir::Uni as int] as nat);
            lemma_count_insert(v, id, peer, Dir::Bi, self.next_reported_remote[Dir::Bi as int] as nat);
        }
        if id.initiator() != self.side {
            let fully_free = id.dir() == Dir::Uni
                || match half {
                    StreamHalf::Send => !self.recv.contains_key(&id),
                    StreamHalf::Recv => !self.send.contains_key(&id),
                };
            if fully_free {
                proof { assert(!self.ids().contains(id)); }
                self.allocated_remote_count[id.dir() as usize] -= 1;
                self.ensure_remote_streams(id.dir());
            } else {
                proof { assert(self.ids().insert(id) =~= self.ids()); }
            }
        }
        if half == StreamHalf::Send {
            self.send_streams -= 1;
        }
    }

    pub(super) fn stream_recv_freed(&mut self, id: StreamId, recv: StreamRecv)
        requires old(self).wf_freeing(id, StreamHalf::Recv), recv is Open, slot_ok(recv, old(self).stream_receive_window),
        ensures
            self.wf(), self.spec_data_recvd() == old(self).spec_data_recvd(),
            self.spec_local_max_data() == old(self).spec_local_max_data(), self.spec_recv() == old(self).spec_recv(),
            self.spec_window() == old(self).spec_window(),
            // [port, Q3] the counts, and a fresh part recycled
            *self == (StreamsState { free_recv: self.free_recv, allocated_remote_count: self.allocated_remote_count,
                max_remote: self.max_remote, send_streams: self.send_streams, ..*old(self) }),
            self.free_recv@ == old(self).free_recv@.push(self.free_recv@.last()),
            self.free_recv@.last() is Free && self.free_recv@.last().inner().fresh(self.stream_receive_window),
    {
        self.free_recv.push(recv.free(self.stream_receive_window));
        self.stream_freed(id, StreamHalf::Recv);
    }

    pub(super) fn max_send_data(&self, id: StreamId) -> (r: VarInt)
        ensures vi(r) == couple::init_credit(*self, id),
    {
        let remote = self.side != id.initiator();
        match id.dir() {
            Dir::Uni => self.initial_max_stream_data_uni,
            // Remote/local appear reversed here because the transport parameters are named from
            // the perspective of the peer.
            Dir::Bi if remote => self.initial_max_stream_data_bidi_local,
            Dir::Bi => self.initial_max_stream_data_bidi_remote,
        }
    }
}

// [port, Q2, QT4] two std `Option` combinators (`take().map(..)`, `get_or_insert_with(..)`) and a variant
// projection, kept verbatim and trusted for this specification: an existing part is opened (a `Free` one becomes
// `Open`, keeping its state), a missing one is created fresh, and the slot ends up holding the returned part, open.
#[inline]
#[verifier::external_body]
#[verifier::deprecated_postcondition_mut_ref_style(false)]
pub(super) fn get_or_insert_recv(opt: &mut Option<StreamRecv>, initial_max_data: u64) -> (r: &mut Recv)
    ensures
        *old(opt) matches Some(sr) ==> *r == sr.inner(),
        *old(opt) is None ==> r.fresh(initial_max_data) && r.wf(),
        *final(opt) matches Some(sr) && sr is Open && sr.inner() == *final(r),
{
    *opt = opt.take().map(|s| match s {
        StreamRecv::Free(recv) => StreamRecv::Open(recv),
        s => s,
    });
    opt.get_or_insert_with(|| StreamRecv::Open(Recv::new(initial_max_data)))
        .as_open_recv_mut()
        .unwrap()
}


// ---- [port, Q8-3] the send interfaces (docs/ghost-log/quinn/roadmap.md §9): a frame is written into the packet
// buffer through one of these. Each requires, while the coupling is live, that the frame stands in the log as the
// last segment's send (the send rule: certified, recorded, then handed out), and holds the statements that wrote the
// frame in the original.

/// [Q8-3] `f` stands in the log as the last segment's send.
pub(super) open spec fn sent_last(log: Seq<ql::Entry>, f: qt::Frame) -> bool {
    &&& log.len() >= 2
    &&& log[log.len() - 2] == ql::Entry::Send(ql::peer_dst(), f)
    &&& log.last() is Close
}

/// [Q8-3] A log that ends with the emission of `f` has it as its last segment's send.
pub(super) proof fn lemma_sent_last(l0: Seq<ql::Entry>, f: qt::Frame, post: qe::Endpoint)
    ensures sent_last(l0 + ql::rec_entries(couple::emit_rec(f, post)), f),
{
    let es = ql::rec_entries(couple::emit_rec(f, post));
    let l = l0 + es;
    assert(es.len() == 4);
    assert(l[l.len() - 2] == es[2]);
    assert(l.last() == es[3]);
}

/// [port, Q8-3, SR] The send interface for MAX_DATA.
fn send_max_data(buf: &mut Vec<u8>, max: VarInt, sent: &mut Tracked<crate::protocol::ghost_log_io::IoRec<qt::Frame>>, Ghost(live): Ghost<bool>, Ghost(log): Ghost<Seq<ql::Entry>>, Ghost(f): Ghost<qt::Frame>)
    requires live ==> sent_last(log, f) && f == (qt::Frame::MaxData { max: vi(max) as nat }),
    ensures buf@ == old(buf)@ + crate::ports::quinn::support_specs::var_enc(0x10) + crate::ports::quinn::support_specs::var_enc(vi(max)),
        sent@@ == (if live { old(sent)@@.push(f) } else { old(sent)@@ }), // [Q8-2] the frame joins the send record
        live ==> crate::protocol::ghost_log_io::sent_gains(old(sent)@@, sent@@, seq![f]), !live ==> crate::protocol::ghost_log_io::sent_same(old(sent)@@, sent@@), // [A24] the send wrapper's contract
{
    proof { if live { sent.borrow_mut().cross(seq![f]); crate::protocol::ghost_log_io::lemma_crossed_one(old(sent)@@, sent@@, f); } }
    buf.write(frame::FrameType::MAX_DATA);
    buf.write(max);
}

/// [port, Q8-3, SR] The send interface for RESET_STREAM.
fn send_reset(buf: &mut Vec<u8>, rs: frame::ResetStream, sent: &mut Tracked<crate::protocol::ghost_log_io::IoRec<qt::Frame>>, Ghost(live): Ghost<bool>, Ghost(log): Ghost<Seq<ql::Entry>>, Ghost(f): Ghost<qt::Frame>)
    requires
        rs.spec_id().spec_value() < varint_bound(),
        live ==> sent_last(log, f) && f == (qt::Frame::ResetStream { id: couple::sid(rs.spec_id()), final_size: vi(rs.spec_final_offset()) as nat }),
    ensures buf@ == old(buf)@ + crate::ports::quinn::support_specs::reset_enc(rs),
        sent@@ == (if live { old(sent)@@.push(f) } else { old(sent)@@ }), // [Q8-2] the frame joins the send record
        live ==> crate::protocol::ghost_log_io::sent_gains(old(sent)@@, sent@@, seq![f]), !live ==> crate::protocol::ghost_log_io::sent_same(old(sent)@@, sent@@), // [A24] the send wrapper's contract
{
    proof { if live { sent.borrow_mut().cross(seq![f]); crate::protocol::ghost_log_io::lemma_crossed_one(old(sent)@@, sent@@, f); } }
    rs.encode(buf);
}

/// [port, Q8-3, SR] The send interface for STOP_SENDING.
fn send_stop(buf: &mut Vec<u8>, frame: &frame::StopSending, sent: &mut Tracked<crate::protocol::ghost_log_io::IoRec<qt::Frame>>, Ghost(live): Ghost<bool>, Ghost(log): Ghost<Seq<ql::Entry>>, Ghost(f): Ghost<qt::Frame>)
    requires
        crate::ports::quinn::support_specs::stop_id(*frame).spec_value() < varint_bound(),
        live ==> sent_last(log, f) && f == (qt::Frame::StopSending { id: couple::sid(crate::ports::quinn::support_specs::stop_id(*frame)) }),
    ensures buf@ == old(buf)@ + crate::ports::quinn::support_specs::stop_enc(*frame),
        sent@@ == (if live { old(sent)@@.push(f) } else { old(sent)@@ }), // [Q8-2] the frame joins the send record
        live ==> crate::protocol::ghost_log_io::sent_gains(old(sent)@@, sent@@, seq![f]), !live ==> crate::protocol::ghost_log_io::sent_same(old(sent)@@, sent@@), // [A24] the send wrapper's contract
{
    proof { if live { sent.borrow_mut().cross(seq![f]); crate::protocol::ghost_log_io::lemma_crossed_one(old(sent)@@, sent@@, f); } }
    frame.encode(buf);
}

/// [port, Q8-3, SR] The send interface for MAX_STREAM_DATA.
fn send_max_stream_data(buf: &mut Vec<u8>, id: StreamId, max: u64, sent: &mut Tracked<crate::protocol::ghost_log_io::IoRec<qt::Frame>>, Ghost(live): Ghost<bool>, Ghost(log): Ghost<Seq<ql::Entry>>, Ghost(f): Ghost<qt::Frame>)
    requires
        id.spec_value() < varint_bound(), max < varint_bound(),
        live ==> sent_last(log, f) && f == (qt::Frame::MaxStreamData { id: couple::sid(id), max: max as nat }),
    ensures buf@ == old(buf)@ + crate::ports::quinn::support_specs::var_enc(0x11) + crate::ports::quinn::support_specs::var_enc(id.spec_value()) + crate::ports::quinn::support_specs::var_enc(max),
        sent@@ == (if live { old(sent)@@.push(f) } else { old(sent)@@ }), // [Q8-2] the frame joins the send record
        live ==> crate::protocol::ghost_log_io::sent_gains(old(sent)@@, sent@@, seq![f]), !live ==> crate::protocol::ghost_log_io::sent_same(old(sent)@@, sent@@), // [A24] the send wrapper's contract
{
    proof { if live { sent.borrow_mut().cross(seq![f]); crate::protocol::ghost_log_io::lemma_crossed_one(old(sent)@@, sent@@, f); } }
    buf.write(frame::FrameType::MAX_STREAM_DATA);
    buf.write(id);
    buf.write_var(max);
}

/// [port, Q8-3, SR] The send interface for MAX_STREAMS.
fn send_max_streams(buf: &mut Vec<u8>, dir: Dir, max: u64, sent: &mut Tracked<crate::protocol::ghost_log_io::IoRec<qt::Frame>>, Ghost(live): Ghost<bool>, Ghost(log): Ghost<Seq<ql::Entry>>, Ghost(f): Ghost<qt::Frame>)
    requires
        max < varint_bound(),
        live ==> sent_last(log, f) && f == (qt::Frame::MaxStreams { dir: couple::dir_v(dir), max: max as nat }),
    ensures buf@ == old(buf)@ + crate::ports::quinn::support_specs::var_enc(if dir == Dir::Bi { 0x12u64 } else { 0x13u64 }) + crate::ports::quinn::support_specs::var_enc(max),
        sent@@ == (if live { old(sent)@@.push(f) } else { old(sent)@@ }), // [Q8-2] the frame joins the send record
        live ==> crate::protocol::ghost_log_io::sent_gains(old(sent)@@, sent@@, seq![f]), !live ==> crate::protocol::ghost_log_io::sent_same(old(sent)@@, sent@@), // [A24] the send wrapper's contract
{
    proof { if live { sent.borrow_mut().cross(seq![f]); crate::protocol::ghost_log_io::lemma_crossed_one(old(sent)@@, sent@@, f); } }
    buf.write(match dir {
        Dir::Uni => frame::FrameType::MAX_STREAMS_UNI,
        Dir::Bi => frame::FrameType::MAX_STREAMS_BIDI,
    });
    buf.write_var(max);
}

/// [port, Q8-3, SR] The send interface for STREAM: the frame's header (its data follows from the send buffer).
fn send_stream_meta(buf: &mut Vec<u8>, meta: &frame::StreamMeta, length: bool, sent: &mut Tracked<crate::protocol::ghost_log_io::IoRec<qt::Frame>>, Ghost(live): Ghost<bool>, Ghost(log): Ghost<Seq<ql::Entry>>, Ghost(f): Ghost<qt::Frame>)
    requires
        crate::ports::quinn::support_specs::meta_id(*meta).spec_value() < varint_bound(), crate::ports::quinn::support_specs::meta_start(*meta) <= crate::ports::quinn::support_specs::meta_end(*meta),
        crate::ports::quinn::support_specs::meta_end(*meta) < varint_bound(),
        live ==> sent_last(log, f) && (f matches qt::Frame::Stream { id, off, data, fin }
            && id == couple::sid(crate::ports::quinn::support_specs::meta_id(*meta)) && off == crate::ports::quinn::support_specs::meta_start(*meta) as nat
            && off + data.len() == crate::ports::quinn::support_specs::meta_end(*meta) as nat && fin == crate::ports::quinn::support_specs::meta_fin(*meta)),
    ensures buf@ == old(buf)@ + crate::ports::quinn::support_specs::meta_enc(*meta, length),
        sent@@ == (if live { old(sent)@@.push(f) } else { old(sent)@@ }), // [Q8-2] the frame joins the send record
        live ==> crate::protocol::ghost_log_io::sent_gains(old(sent)@@, sent@@, seq![f]), !live ==> crate::protocol::ghost_log_io::sent_same(old(sent)@@, sent@@), // [A24] the send wrapper's contract
{
    proof { if live { sent.borrow_mut().cross(seq![f]); crate::protocol::ghost_log_io::lemma_crossed_one(old(sent)@@, sent@@, f); } }
    meta.encode(length, buf);
}

// ---- [port, Q4c] the port's run theorem (docs/ghost-log/quinn/roadmap.md Q4c), as smoltcp's `theorem_port_run`

/// The run theorem's configuration: each side's coupling constants and the fresh endpoint its coupling starts from.
pub open spec fn port_cfg(a: StreamsState, b: StreamsState) -> qcomp::QCfg {
    qcomp::QCfg { cc: a.spec_gc(), cs: b.spec_gc(), ec: a.spec_g0(), es: b.spec_g0() }
}

/// The two sides' ghost logs.
pub open spec fn port_logs(a: StreamsState, b: StreamsState) -> Seq<Seq<ql::Entry>> {
    seq![a.spec_glog(), b.spec_glog()]
}

/// THE PORT'S RUN THEOREM: the stream layers of a client and a server, both coupled, whose run meets the per-call
/// contracts of `ghost_log_run::run_ok` (each runs one call at a time; every frame one consumed, the other emitted
/// in a call that began earlier) have a schedule of their calls under which their ghost logs form a behavior of the
/// two-endpoint model (`dist.rs`). At every step of it both endpoints satisfy P1–P5 and every read hands over what
/// the peer application wrote at those offsets, each offset once (P6); it ends at the endpoints the two hold now.
pub proof fn theorem_port_run(a: StreamsState, b: StreamsState, stamp: Seq<Seq<int>>) -> (sched: Seq<int>)
    requires
        a.coupled(), b.coupled(),
        a.spec_g0().me == qt::Side::Client, b.spec_g0().me == qt::Side::Server,
        crate::protocol::ghost_log_run::run_ok::<ql::QuicP>(port_cfg(a, b), port_logs(a, b), stamp),
    ensures
        crate::protocol::Quic::dist::is_behavior(a.spec_gc(), b.spec_gc(),
            qcomp::behavior_of(port_cfg(a, b), port_logs(a, b), sched),
            qcomp::steps_of(port_cfg(a, b), port_logs(a, b), sched)),
        forall|k: int| 0 <= k < sched.len() ==> #[trigger] qcomp::safe_at(port_cfg(a, b),
            qcomp::behavior_of(port_cfg(a, b), port_logs(a, b), sched),
            qcomp::steps_of(port_cfg(a, b), port_logs(a, b), sched), k),
        qcomp::ds_at(port_cfg(a, b), port_logs(a, b), sched, sched.len() as int).client == a.spec_g(),
        qcomp::ds_at(port_cfg(a, b), port_logs(a, b), sched, sched.len() as int).server == b.spec_g(),
        crate::protocol::Quic::safety::inv(a.spec_g()) && crate::protocol::Quic::safety::inv(b.spec_g()),
{
    let q = port_cfg(a, b);
    let logs = port_logs(a, b);
    reveal(couple::coupled_ghost);
    assert(couple::coupled_ghost(a.gon@, a.glog@.start(), a.glog@.consts(), a.glog@@, a.g()));
    assert(couple::coupled_ghost(b.gon@, b.glog@.start(), b.glog@.consts(), b.glog@@, b.g()));
    qcomp::lemma_fresh_side(a.glog@.start(), qt::Side::Client);
    qcomp::lemma_fresh_side(b.glog@.start(), qt::Side::Server);
    assert(logs[0] == a.glog@@ && logs[1] == b.glog@@);
    assert(qcomp::certs_ok(q, logs));
    qcomp::theorem_run_safety(q, logs, stamp)
}

} // verus!
