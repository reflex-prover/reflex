// [port, seeded] quinn-proto `src/connection/streams/mod.rs` at the pin (third_party/quinn.lock), by scripts/port_seed_quinn.py.
use std::{
    collections::{BinaryHeap, hash_map},
    io,
};

use crate::ports::quinn::shims::bytes::Bytes;

use super::spaces::{Retransmits, ThinRetransmits};
use crate::ports::quinn::{Dir, StreamId, VarInt, connection::streams::state::get_or_insert_recv, frame};

use vstd::prelude::*;
use state::{buffered_fn, lemma_counted_def, lemma_queue_ok_def, lemma_send_accessors_def, lemma_wf_def};
use crate::ports::quinn::support_specs::{
    axiom_stream_id_key_model, axiom_varint_bound, lemma_insert_existing_dom, lemma_insert_same, lemma_map_sum_insert,
    lemma_map_sum_remove, lemma_remove_absent, vi,
};
use crate::ports::raftrs::shims::group_get_mut;
// [port, Q3] the spec and its ghost log, for the coupling (docs/ghost-log/quinn/coupling.md)
use crate::protocol::Quic::types as qt;
use crate::protocol::Quic::endpoint as qe;
use crate::protocol::Quic::ghost_log as ql;

mod recv;
use recv::{Recv, RecvState};
pub use recv::{Chunks, ReadError, ReadableError};

mod send;
pub(crate) use send::{ByteSlice, BytesArray};
use send::{BytesSource, Send, SendState};
pub use send::{FinishError, WriteError, Written};

mod state;
#[allow(unreachable_pub)] // fuzzing only
pub use state::StreamsState;

// [port, own, Q3] the coupling with the spec (docs/ghost-log/quinn/coupling.md)
pub(crate) mod couple;
pub(crate) mod exec_bridge; // [Q8-6] quinn as an instance of the run model (docs/ghost-log/quinn/roadmap.md §9)

verus! {

broadcast use {crate::protocol::ghost_log_handle::GLog::lemma_spec_of_from, lemma_wf_def, lemma_counted_def, lemma_queue_ok_def, lemma_send_accessors_def, axiom_stream_id_key_model, crate::ports::quinn::support_specs::axiom_stream_id_concrete_eq,
    axiom_varint_bound,
    crate::ports::raftrs::shims::group_get_mut, crate::ports::hash_wf::group_hash_wf, lemma_insert_existing_dom, lemma_insert_same, lemma_remove_absent,
    vstd::std_specs::hash::group_hash_axioms, crate::ports::hash_wf::group_tables_wf}; // group_tables_wf: [trusted, Verus 0.2026.12] see ports/hash_wf.rs

/// Access to streams
pub struct Streams<'a> {
    pub(super) state: &'a mut StreamsState,
    pub(super) conn_state: &'a super::State,
}

#[allow(clippy::needless_lifetimes)] // Needed for cfg(fuzzing)
impl<'a> Streams<'a> {
    #[cfg(fuzzing)]
    pub fn new(state: &'a mut StreamsState, conn_state: &'a super::State) -> Self {
        Self { state, conn_state }
    }

    /// [port, Q2] The state the handle reaches satisfies the invariant (the host keeps it so between calls).
    pub closed spec fn ok(&self) -> bool {
        self.state.wf()
    }

    /// [port, Q3] The coupling, the log, and the spec endpoint, as the handle sees the state.
    pub closed spec fn coupled_live(&self) -> bool {
        self.state.coupled_live()
    }

    /// [Q10, query] The streams of a direction the peer has opened, in the replay.
    pub closed spec fn peer_opened(&self, d: Dir) -> nat {
        self.state.peer_opened(d)
    }

    pub closed spec fn logged_app(&self, o: &Self, step: qe::Step) -> bool {
        &&& self.state.glog@@ == o.state.glog@@ + ql::rec_entries(couple::app_rec(step, self.state.g()))
        &&& crate::protocol::ghost_log_io::sent_same(o.state.gsent@@, self.state.gsent@@) && crate::protocol::ghost_log_io::recvd_same(o.state.grecvd@@, self.state.grecvd@@) // [A24] no I/O
    }

    pub closed spec fn gsame(&self, o: &Self) -> bool {
        &&& self.state.glog == o.state.glog
        &&& self.state.gon == o.state.gon && self.state.gsent == o.state.gsent && self.state.grecvd == o.state.grecvd
        &&& crate::protocol::ghost_log_io::sent_same(o.state.gsent@@, self.state.gsent@@) && crate::protocol::ghost_log_io::recvd_same(o.state.grecvd@@, self.state.grecvd@@) // [A24] no I/O
    }

    pub closed spec fn spec_g(&self) -> qe::Endpoint {
        self.state.g()
    }

    /// Open a single stream if possible
    ///
    /// Returns `None` if the streams in the given direction are currently exhausted.
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn open(&mut self, dir: Dir) -> (r: Option<StreamId>)
        requires old(self).ok(),
        ensures
            final(self).ok(),
            // [Q3] the spec's `Open`, and the id returned is the stream it opens (IOMatch); nothing when it fails
            old(self).coupled_live() ==> final(self).coupled_live() && match r {
                Some(id) => final(self).logged_app(old(self), qe::Step::Open { dir: couple::dir_v(dir) })
                    && couple::sid(id) == (qt::Sid { initiator: old(self).spec_g().me, dir: couple::dir_v(dir),
                        index: qe::local_opened(old(self).spec_g(), couple::dir_v(dir)) }),
                None => final(self).gsame(old(self)),
            },
    {
        let ghost live = old(self).coupled_live();
        let ghost s_in = *self.state;
        proof { if live { StreamsState::lemma_coupled_parts(s_in); } }
        if self.conn_state.is_closed() {
            proof { if live { StreamsState::lemma_coupled_intro(*self.state); } } // [port, Q3]
            return None;
        }

        if self.state.next[dir as usize] >= self.state.max[dir as usize] {
            self.state.streams_blocked[dir as usize] = true;
            proof { // [port, Q3] `streams_blocked` is not in the view
                if live {
                    couple::lemma_rel_views(s_in, *self.state, s_in.g(), s_in.glog@.consts());
                    StreamsState::lemma_coupled_intro(*self.state);
                }
            }
            return None;
        }

        let ghost s0 = *self.state;
        self.state.next[dir as usize] += 1;
        let id = StreamId::new(self.state.side, dir, self.state.next[dir as usize] - 1);
        let ghost s1 = *self.state;
        proof { StreamsState::lemma_opening(s0, s1, id); }
        self.state.insert_local(id);
        self.state.send_streams += 1;
        proof { StreamsState::lemma_opened(s1, *self.state, id); }
        // [port, Q3, ghost] the spec's `Open`
        let ghost gpost = couple::open_post(s0.glog@.consts(), s0.g(), couple::dir_v(dir));
        let ghost s2 = *self.state;
        proof {
            if live {
                StreamsState::lemma_coupled_parts(s0);
                couple::lemma_rel_open_local(s0, s2, id, s0.g(), s0.glog@.consts());
                couple::lemma_log_app(s0.glog@.start(), s0.glog@.consts(), s0.glog@@, s0.g(), qe::Step::Open { dir: couple::dir_v(dir) }, gpost);
                couple::lemma_counters_of(s0, s0.g(), s0.glog@.consts());
                crate::ports::quinn::lemma_spec_new_fields(s0.side, dir, s0.next[dir as int]);
            }
        }
        proof { if live { reveal(couple::coupled_ghost); couple::glog_rec(self.state.glog.borrow_mut(), self.state.grecvd.borrow_mut(), couple::app_rec(
            qe::Step::Open { dir: couple::dir_v(dir) }, gpost)); } } // [Q8-1] // [port, Q3, ghost]
        proof {
            if live {
                couple::lemma_rel_code(s2, *self.state, gpost, s0.glog@.consts());
                StreamsState::lemma_coupled_intro(*self.state);
            }
        }
        Some(id)
    }

    /// Accept a remotely initiated stream of a certain directionality, if possible
    ///
    /// Returns `None` if there are no new incoming streams for this connection.
    /// Has no impact on the data flow-control or stream concurrency limits.
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn accept(&mut self, dir: Dir) -> (r: Option<StreamId>)
        requires old(self).ok(),
        ensures
            final(self).ok(),
            // [Q3] no step (what the peer opened is already in the spec)
            old(self).coupled_live() ==> final(self).coupled_live() && final(self).gsame(old(self)),
            // [Q10, query] the id handed to the application is a stream the peer opened, in the replay
            old(self).coupled_live() ==> (r matches Some(id) ==> id.spec_dir() == dir && (id.spec_index() as nat) < old(self).peer_opened(dir)),
    {
        proof { if old(self).coupled_live() { StreamsState::lemma_live_same_forall(*self.state); StreamsState::lemma_queries(*self.state); } }
        proof { // [Q10] whichever side the peer is
            crate::ports::quinn::lemma_spec_new_fields(crate::ports::quinn::Side::Client, dir, self.state.next_reported_remote[dir as int]);
            crate::ports::quinn::lemma_spec_new_fields(crate::ports::quinn::Side::Server, dir, self.state.next_reported_remote[dir as int]);
        }
        if self.state.next_remote[dir as usize] == self.state.next_reported_remote[dir as usize] {
            return None;
        }

        let ghost s0 = *self.state;
        let x = self.state.next_reported_remote[dir as usize];
        self.state.next_reported_remote[dir as usize] = x + 1;
        if dir == Dir::Bi {
            self.state.send_streams += 1;
        }
        proof { StreamsState::lemma_accepted(s0, *self.state, dir); }

        Some(StreamId::new(!self.state.side, dir, x))
    }

    #[cfg(fuzzing)]
    pub fn state(&mut self) -> &mut StreamsState {
        self.state
    }

    /// The number of streams that may have unacknowledged data.
    pub fn send_streams(&self) -> usize {
        self.state.send_streams
    }

    /// The number of remotely initiated open streams of a certain directionality.
    ///
    /// Includes remotely initiated streams, which have not been accepted via [`accept`](Self::accept).
    /// These streams count against the respective concurrency limit reported by
    /// [`Connection::max_concurrent_streams`](super::Connection::max_concurrent_streams).
    pub fn remote_open_streams(&self, dir: Dir) -> (r: u64)
        requires self.ok(),
        ensures // [Q10, query] at most the streams the peer opened, in the replay
            self.coupled_live() ==> r as nat <= self.peer_opened(dir),
    {
        proof { StreamsState::lemma_remote_open(*self.state, dir); if self.coupled_live() { StreamsState::lemma_queries(*self.state); } }
        // total opened - total closed = total opened - ( total permitted - total permitted unclosed )
        self.state.next_remote[dir as usize]
            - (self.state.max_remote[dir as usize]
                - self.state.allocated_remote_count[dir as usize])
    }
}

} // verus!

verus! {

/// Access to streams
pub struct RecvStream<'a> {
    pub(super) id: StreamId,
    pub(super) state: &'a mut StreamsState,
    pub(super) pending: &'a mut Retransmits,
}

impl RecvStream<'_> {
    /// [port, Q2] The state the handle reaches satisfies the invariant.
    pub closed spec fn ok(&self) -> bool {
        self.state.wf()
    }

    /// [port, Q3] The coupling and the log, as the handle sees them (as `SendStream`'s).
    pub closed spec fn coupled_live(&self) -> bool {
        self.state.coupled_live()
    }

    pub closed spec fn gsame(&self, o: &Self) -> bool {
        &&& self.state.glog == o.state.glog
        &&& self.state.gon == o.state.gon && self.state.gsent == o.state.gsent && self.state.grecvd == o.state.grecvd
        &&& crate::protocol::ghost_log_io::sent_same(o.state.gsent@@, self.state.gsent@@) && crate::protocol::ghost_log_io::recvd_same(o.state.grecvd@@, self.state.grecvd@@) // [A24] no I/O
    }

    pub closed spec fn logged_app(&self, o: &Self, step: qe::Step) -> bool {
        &&& self.state.glog@@ == o.state.glog@@ + ql::rec_entries(couple::app_rec(step, self.state.g()))
        &&& crate::protocol::ghost_log_io::sent_same(o.state.gsent@@, self.state.gsent@@) && crate::protocol::ghost_log_io::recvd_same(o.state.grecvd@@, self.state.grecvd@@) // [A24] no I/O
    }

    pub closed spec fn spec_id(&self) -> StreamId {
        self.id
    }

    pub closed spec fn spec_state(&self) -> StreamsState {
        *self.state
    }

    /// [port, Q3] The spec's `Stop`, then `Free` when the code disposed of the state at once.
    pub closed spec fn logged_stop(&self, o: &Self) -> bool {
        &&& {
            let x = couple::sid(o.id);
            let mid = qe::with_rx(o.state.g(), x, couple::stop_rx(qe::rx_of(o.state.g(), x)));
            ||| self.state.glog@@ == o.state.glog@@ + ql::rec_entries(couple::app_rec(qe::Step::Stop { id: x }, self.state.g()))
            ||| self.state.glog@@ == o.state.glog@@ + ql::rec_entries(couple::app_rec(qe::Step::Stop { id: x }, mid))
                + ql::rec_entries(couple::app_rec(qe::Step::Free { id: x }, self.state.g()))
        }
        &&& crate::protocol::ghost_log_io::sent_same(o.state.gsent@@, self.state.gsent@@) && crate::protocol::ghost_log_io::recvd_same(o.state.grecvd@@, self.state.grecvd@@) // [A24] no I/O
    }

    /// Read from the given recv stream
    ///
    /// `max_length` limits the maximum size of the returned `Bytes` value; passing `usize::MAX`
    /// will yield the best performance. `ordered` will make sure the returned chunk's offset will
    /// have an offset exactly equal to the previously returned offset plus the previously returned
    /// bytes' length.
    ///
    /// Yields `Ok(None)` if the stream was finished. Otherwise, yields a segment of data and its
    /// offset in the stream. If `ordered` is `false`, segments may be received in any order, and
    /// the `Chunk`'s `offset` field can be used to determine ordering in the caller.
    ///
    /// While most applications will prefer to consume stream data in order, unordered reads can
    /// improve performance when packet loss occurs and data cannot be retransmitted before the flow
    /// control window is filled. On any given stream, you can switch from ordered to unordered
    /// reads, but ordered reads on streams that have seen previous unordered reads will return
    /// `ReadError::IllegalOrderedRead`.
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn read(&mut self, ordered: bool) -> (r: Result<Chunks<'_>, ReadableError>)
        requires old(self).ok(),
        ensures
            r matches Ok(c) ==> c.inv() && c.live(),
            // [Q3] no step: the read holds the stream's part, coupled (`Chunks::coupled_live`)
            old(self).coupled_live() ==> match r {
                Ok(c) => c.coupled_live() && c.ghost_eq_to(old(self).spec_state())
                    && c.spec_id() == old(self).spec_id(),
                Err(_) => final(self).coupled_live() && final(self).gsame(old(self)),
            },
    {
        Chunks::new(self.id, ordered, self.state, self.pending)
    }

    /// Stop accepting data on the given receive stream
    ///
    /// Discards unread data and notifies the peer to stop transmitting. Once stopped, further
    /// attempts to operate on a stream will yield `ClosedStream` errors.
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    #[verifier::rlimit(30)] // [port, Q3] the coupling's proof
    pub fn stop(&mut self, error_code: VarInt) -> (r: Result<(), ClosedStream>)
        requires old(self).ok(),
        ensures
            final(self).ok(),
            // [Q3] the spec's `Stop` (and `Free` when the final size is known) on success, nothing on an error
            old(self).coupled_live() ==> final(self).coupled_live() && match r {
                Ok(_) => final(self).logged_stop(old(self)),
                Err(_) => final(self).gsame(old(self)),
            },
    {
        let ghost live = old(self).coupled_live();
        let ghost s0 = *self.state;
        proof {
            if live { StreamsState::lemma_live_same_forall(s0); }
            if !s0.recv@.contains_key(self.id) { lemma_remove_absent(s0.recv@, self.id); }
        }
        let mut entry = match self.state.recv.entry(self.id) {
            hash_map::Entry::Occupied(s) => s,
            hash_map::Entry::Vacant(_) => return Err(ClosedStream { _private: () }),
        };
        let stream = get_or_insert_recv(entry.get_mut(), self.state.stream_receive_window);
        let ghost rs0 = *stream;
        let ghost x = couple::sid(self.id);
        let ghost r = qe::rx_of(s0.g(), x);
        proof {
            if live {
                // the slot's part (re-opened, or created fresh) reads as the spec's
                StreamsState::lemma_coupled_parts(s0);
                couple::lemma_rel_rx_held(s0, s0.g(), s0.glog@.consts(), self.id);
                if s0.recv@[self.id] is None { couple::lemma_fresh_recv(rs0, s0.stream_receive_window); }
                assert(couple::recv_ok(rs0, r));
                StreamsState::lemma_live_rx_forall(s0, self.id);
            }
        }

        let (read_credits, stop_sending) = stream.stop()?;
        if stop_sending.should_transmit() {
            self.pending.stop_sending.push(frame::StopSending {
                id: self.id,
                error_code,
            });
        }
        // [port, Q3, ghost] the spec's `Stop`
        let ghost r1 = couple::stop_rx(r);
        let ghost g1 = qe::with_rx(s0.g(), x, r1);
        let ghost freed = stream.state != RecvState::Recv { size: None };
        let ghost rf = if freed { qe::Rx { freed: true, ..r1 } } else { r1 };
        let ghost gend = qe::with_rx(s0.g(), x, rf);
        let ghost log1 = s0.glog@@ + ql::rec_entries(couple::app_rec(qe::Step::Stop { id: x }, g1));
        proof {
            if live {
                couple::lemma_stop_part(rs0, *stream, r);
                couple::lemma_stop_steps(s0.glog@.consts(), s0.g(), x);
                couple::lemma_log_app(s0.glog@.start(), s0.glog@.consts(), s0.glog@@, s0.g(), qe::Step::Stop { id: x }, g1);
            }
        }

        // We need to keep stopped streams around until they're finished or reset so we can update
        // connection-level flow control to account for discarded data. Otherwise, we can discard
        // state immediately.
        if !stream.final_offset_unknown() {
            let recv = entry.remove().expect("must have recv when stopping");
            proof { StreamsState::lemma_recv_removed(s0, *self.state, self.id); }
            self.state.stream_recv_freed(self.id, recv);
            // [port, Q3, ghost] the code disposed of the stream: the spec's `Free`
            proof { if live { couple::lemma_log_app(s0.glog@.start(), s0.glog@.consts(), log1, g1, qe::Step::Free { id: x }, gend); } }
        }

        if self.state.add_read_credits(read_credits).should_transmit() {
            self.pending.max_data = true;
        }
        let ghost s2 = *self.state;
        proof {
            if live {
                if freed { assert(s2.recv@ =~= s0.recv@.remove(self.id)); }
                couple::lemma_rel_counters(s0, s0.g(), s0.glog@.consts());
                couple::lemma_rx_totals(s0.g(), x, rf);
                couple::lemma_rel_rx_update(s0, s2, self.id, s0.g(), s0.glog@.consts(), rf);
            }
        }
        proof { if live {   // [port, Q3, ghost] [Q8-1] the `Stop` segment, then the `Free` segment when the stream was freed
            reveal(couple::coupled_ghost);
            couple::glog_rec(self.state.glog.borrow_mut(), self.state.grecvd.borrow_mut(), couple::app_rec(qe::Step::Stop { id: x }, g1));
            if freed { couple::glog_rec(self.state.glog.borrow_mut(), self.state.grecvd.borrow_mut(), couple::app_rec(qe::Step::Free { id: x }, gend)); }
        } }
        proof {
            if live {
                couple::lemma_rel_code(s2, *self.state, gend, s0.glog@.consts());
                StreamsState::lemma_coupled_intro(*self.state);
            }
        }

        Ok(())
    }

    /// Check whether this stream has been reset by the peer, returning the reset error code if so
    ///
    /// After returning `Ok(Some(_))` once, stream state will be discarded and all future calls will
    /// return `Err(ClosedStream)`.
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn received_reset(&mut self) -> (r: Result<Option<VarInt>, ClosedStream>)
        requires old(self).ok(),
        ensures
            final(self).ok(),
            // [Q3] the spec's `Free` when the reset is reported (the code disposes of the state), nothing otherwise
            old(self).coupled_live() ==> final(self).coupled_live() && match r {
                Ok(Some(_)) => final(self).logged_app(old(self), qe::Step::Free { id: couple::sid(old(self).spec_id()) }),
                _ => final(self).gsame(old(self)),
            },
    {
        let ghost live = old(self).coupled_live();
        let ghost s0 = *self.state;
        proof { if live { StreamsState::lemma_live_same_forall(s0); } }
        let hash_map::Entry::Occupied(entry) = self.state.recv.entry(self.id) else {
            return Err(ClosedStream { _private: () });
        };
        // [port, T3] `.and_then(|s| s.as_open_recv())` -> the equivalent `match`
        let Some(s) = (match entry.get().as_ref() {
            Some(s) => s.as_open_recv(),
            None => None,
        }) else {
            return Ok(None);
        };
        if s.stopped {
            return Err(ClosedStream { _private: () });
        }
        let Some(code) = s.reset_code() else {
            return Ok(None);
        };

        // Clean up state after application observes the reset, since there's no reason for the
        // application to attempt to read or stop the stream once it knows it's reset
        let (_, recv) = entry.remove_entry();
        proof { StreamsState::lemma_recv_removed(s0, *self.state, self.id); }
        self.state
            .stream_recv_freed(self.id, recv.expect("must have recv on reset"));
        self.state.queue_max_stream_id(self.pending);
        // [port, Q3, ghost] the code disposed of a reset stream: the spec's `Free` (its final size known, all of it
        // counted as consumed)
        let ghost x = couple::sid(self.id);
        let ghost r = qe::rx_of(s0.g(), x);
        let ghost rf = qe::Rx { freed: true, ..r };
        let ghost gend = qe::with_rx(s0.g(), x, rf);
        let ghost s2 = *self.state;
        proof {
            if live {
                StreamsState::lemma_coupled_parts(s0);
                couple::lemma_rel_rx_held(s0, s0.g(), s0.glog@.consts(), self.id);
                couple::lemma_rel_counters(s0, s0.g(), s0.glog@.consts());
                couple::lemma_with_rx_twice(s0.g(), x, r, rf);
                assert(qe::endpoint_step(s0.glog@.consts(), s0.g(), gend, None, None, qe::Step::Free { id: x }));
                couple::lemma_log_app(s0.glog@.start(), s0.glog@.consts(), s0.glog@@, s0.g(), qe::Step::Free { id: x }, gend);
                assert(s2.recv@ =~= s0.recv@.remove(self.id));
                couple::lemma_rx_totals(s0.g(), x, rf);
                couple::lemma_rel_rx_update(s0, s2, self.id, s0.g(), s0.glog@.consts(), rf);
            }
        }
        proof { if live { reveal(couple::coupled_ghost); couple::glog_rec(self.state.glog.borrow_mut(), self.state.grecvd.borrow_mut(), couple::app_rec(qe::Step::Free { id: x },
            gend)); } } // [Q8-1] // [port, Q3, ghost]
        proof {
            if live {
                couple::lemma_rel_code(s2, *self.state, gend, s0.glog@.consts());
                StreamsState::lemma_coupled_intro(*self.state);
            }
        }

        Ok(Some(code))
    }
}

} // verus!

verus! {

/// Access to streams
pub struct SendStream<'a> {
    pub(super) id: StreamId,
    pub(super) state: &'a mut StreamsState,
    pub(super) pending: &'a mut Retransmits,
    pub(super) conn_state: &'a super::State,
}

#[allow(clippy::needless_lifetimes)] // Needed for cfg(fuzzing)
impl<'a> SendStream<'a> {
    #[cfg(fuzzing)]
    pub fn new(
        id: StreamId,
        state: &'a mut StreamsState,
        pending: &'a mut Retransmits,
        conn_state: &'a super::State,
    ) -> Self {
        Self {
            id,
            state,
            pending,
            conn_state,
        }
    }

    /// [port, Q2] The state the handle reaches satisfies the invariant.
    pub closed spec fn ok(&self) -> bool {
        self.state.wf()
    }

    /// [port, Q2, contract (finding Q6)] The application finishes or resets only a stream it opened or accepted.
    pub closed spec fn may_close(&self) -> bool {
        self.state.counted(self.id)
    }

    /// [port, Q3] The coupling, the log, the spec endpoint and the stream, as the handle sees them.
    pub closed spec fn coupled_live(&self) -> bool {
        self.state.coupled_live()
    }

    pub closed spec fn logged_app(&self, o: &Self, step: qe::Step) -> bool {
        &&& self.state.glog@@ == o.state.glog@@ + ql::rec_entries(couple::app_rec(step, self.state.g()))
        &&& crate::protocol::ghost_log_io::sent_same(o.state.gsent@@, self.state.gsent@@) && crate::protocol::ghost_log_io::recvd_same(o.state.grecvd@@, self.state.grecvd@@) // [A24] no I/O
    }

    pub closed spec fn gsame(&self, o: &Self) -> bool {
        &&& self.state.glog == o.state.glog
        &&& self.state.gon == o.state.gon && self.state.gsent == o.state.gsent && self.state.grecvd == o.state.grecvd
        &&& crate::protocol::ghost_log_io::sent_same(o.state.gsent@@, self.state.gsent@@) && crate::protocol::ghost_log_io::recvd_same(o.state.grecvd@@, self.state.grecvd@@) // [A24] no I/O
    }

    pub closed spec fn spec_id(&self) -> StreamId {
        self.id
    }

    pub closed spec fn spec_g(&self) -> qe::Endpoint {
        self.state.g()
    }

    /// [port, Q3] The bytes the spec's send part of the stream gained from `o` (a `Write`'s bytes).
    pub closed spec fn wrote(&self, o: &Self) -> Seq<u8> {
        let x = couple::sid(o.id);
        let a = qe::tx_of(o.state.g(), x).out;
        let b = qe::tx_of(self.state.g(), x).out;
        b.subrange(a.len() as int, b.len() as int)
    }

    /// Send data on the given stream
    ///
    /// Returns the number of bytes successfully written.
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn write(&mut self, data: &[u8]) -> (r: Result<usize, WriteError>)
        requires old(self).ok(),
        ensures
            final(self).ok(),
            // [Q3] the spec's `Write` with the bytes taken on success, nothing on an error
            old(self).coupled_live() ==> final(self).coupled_live() && match r {
                Ok(n) => final(self).logged_app(old(self), qe::Step::Write { id: couple::sid(old(self).spec_id()),
                    bytes: final(self).wrote(old(self)) }) && final(self).wrote(old(self)).len() == n
                    // IOMatch: the bytes written are the first `n` of `data`
                    && final(self).wrote(old(self)) == data@.subrange(0, n as int),
                Err(_) => final(self).gsame(old(self)),
            },
    {
        Ok(self.write_source(&mut ByteSlice::from_slice(data))?.bytes)
    }

    /// Send data on the given stream
    ///
    /// Returns the number of bytes and chunks successfully written.
    /// Note that this method might also write a partial chunk. In this case
    /// [`Written::chunks`] will not count this chunk as fully written. However
    /// the chunk will be advanced and contain only non-written data after the call.
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn write_chunks(&mut self, data: &mut [Bytes]) -> (r: Result<Written, WriteError>)
        requires old(self).ok(),
        ensures
            final(self).ok(),
            // [Q3] as `write`; the bytes written are the chunks' first `w.bytes`, in order
            old(self).coupled_live() ==> final(self).coupled_live() && match r {
                Ok(w) => final(self).logged_app(old(self), qe::Step::Write { id: couple::sid(old(self).spec_id()),
                    bytes: final(self).wrote(old(self)) }) && final(self).wrote(old(self)).len() == w.bytes
                    && final(self).wrote(old(self))
                        == crate::ports::quinn::connection::send_buffer::seg_bytes(old(data)@).subrange(0, w.bytes as int),
                Err(_) => final(self).gsame(old(self)),
            },
    {
        self.write_source(&mut BytesArray::from_chunks(data))
    }

    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    #[verifier::rlimit(30)] // [port, Q3] the coupling's proof
    fn write_source<B: BytesSource>(&mut self, source: &mut B) -> (r: Result<Written, WriteError>)
        requires old(self).ok(), old(source).count() <= usize::MAX,
        ensures
            final(self).ok(),
            // [Q3] the spec's `Write` with the bytes taken on success, nothing on an error
            old(self).coupled_live() ==> final(self).coupled_live() && match r {
                Ok(w) => final(self).logged_app(old(self), qe::Step::Write { id: couple::sid(old(self).spec_id()),
                    bytes: final(self).wrote(old(self)) }) && final(self).wrote(old(self)).len() == w.bytes
                    // IOMatch: the bytes written are the source's first `w.bytes`
                    && final(self).wrote(old(self)) == old(source).rest().subrange(0, w.bytes as int),
                Err(_) => final(self).gsame(old(self)),
            },
    {
        let ghost live = old(self).coupled_live();
        if self.conn_state.is_closed() {
            trace!(%self.id, "write blocked; connection draining");
            return Err(WriteError::Blocked);
        }

        let limit = self.state.write_limit();

        let max_send_data = self.state.max_send_data(self.id);

        let ghost s1 = *self.state;
        proof { if live { StreamsState::lemma_live_same_forall(s1); } }
        // [port, Q2] the closure's specification (an annotation)
        let stream = self
            .state
            .send
            .get_mut(&self.id)
            .ok_or(WriteError::ClosedStream)?
            .get_or_insert_with(|| -> (r: Box<Send>)
                ensures r.wf(), r.state == SendState::Ready, r.pending.spec_buffered() == 0, !r.connection_blocked,
                    r.max_data == vi(max_send_data), r.pending.spec_offset() == 0, r.pending.spec_unsent() == 0,
                    r.stop_reason is None, forall|y: u64| !#[trigger] r.pending.spec_lost(y),
                    r.pending.spec_data() == Seq::<u8>::empty(), r.pending.spec_base() == 0,
            { Send::new(max_send_data) });

        let ghost b0 = *stream;
        let ghost x = couple::sid(self.id);
        let ghost t = qe::tx_of(s1.g(), x);
        proof {
            if live {
                // the slot now holds `b0` (a new part, or the old one), which reads as the spec's part; the exits
                // below change only fields outside the view
                StreamsState::lemma_coupled_parts(s1);
                couple::lemma_rel_tx_held(s1, s1.g(), s1.glog@.consts(), self.id);
                couple::lemma_slot_part(s1, s1.g(), s1.glog@.consts(), self.id, *b0);
                StreamsState::lemma_live_tx_view_forall(s1, self.id);
            }
        }
        if limit == 0 {
            trace!(
                stream = %self.id, max_data = self.state.max_data, data_sent = self.state.data_sent,
                "write blocked by connection-level flow control or send window"
            );
            if !stream.connection_blocked {
                stream.connection_blocked = true;
                proof {
                    assert forall|j: int| 0 <= j < self.state.connection_blocked@.len()
                        implies #[trigger] self.state.connection_blocked@[j] != self.id by {
                        assert(s1.cb_ok(s1.connection_blocked@[j]));
                    }
                }
                self.state.connection_blocked.push(self.id);
            }
            // Only report blocking on the peer's limit, not on our own send window
            if self.state.data_sent == self.state.max_data
                && self.state.data_blocked_limit != Some(self.state.max_data)
            {
                self.state.data_blocked_limit = Some(self.state.max_data);
                self.pending.data_blocked = true;
            }
            proof { lemma_map_sum_insert(s1.send@, buffered_fn(), self.id, self.state.send@[self.id]); }
            return Err(WriteError::Blocked);
        }

        let was_pending = stream.is_pending();
        let written = match stream.write(source, limit) {
            Ok(written) => written,
            Err(WriteError::Blocked) => {
                if stream.data_blocked_limit != Some(stream.max_data) {
                    stream.data_blocked_limit = Some(stream.max_data);
                    self.pending.stream_data_blocked.insert(self.id);
                }
                proof { lemma_map_sum_insert(s1.send@, buffered_fn(), self.id, self.state.send@[self.id]); }
                return Err(WriteError::Blocked);
            }
            Err(e) => {
                proof { lemma_map_sum_insert(s1.send@, buffered_fn(), self.id, self.state.send@[self.id]); }
                return Err(e)
            }
        };
        self.state.data_sent += written.bytes as u64;
        self.state.buffered_data += written.bytes as u64;
        trace!(stream = %self.id, "wrote {} bytes", written.bytes);
        if !was_pending {
            self.state.pending.push_pending(self.id, stream.priority);
        }
        proof { lemma_map_sum_insert(s1.send@, buffered_fn(), self.id, self.state.send@[self.id]); }
        // [port, Q3, ghost] the spec's `Write`, with the bytes the send buffer took
        let ghost d0 = b0.pending.spec_data();
        let ghost d1 = self.state.send@[self.id]->0.pending.spec_data();
        let ghost bytes = d1.subrange(d0.len() as int, d1.len() as int);
        let ghost tw = qe::Tx { out: t.out + bytes, ..t };
        let ghost post = qe::with_tx(s1.g(), x, tw);
        let ghost s2 = *self.state;
        proof {
            if live {
                // the bytes held grew by the bytes written
                b0.pending.lemma_wf_bounds();
                assert(d1 =~= d0 + bytes);
                assert(tw.out.subrange(b0.pending.spec_base(), tw.out.len() as int) =~= d0 + bytes);
                couple::lemma_rel_tx_update(s1, s2, self.id, s1.g(), s1.glog@.consts(), tw);
                assert(qe::endpoint_step(s1.glog@.consts(), s1.g(), post, None, None, qe::Step::Write { id: x, bytes }));
                couple::lemma_log_app(s1.glog@.start(), s1.glog@.consts(), s1.glog@@, s1.g(), qe::Step::Write { id: x, bytes }, post);
                couple::lemma_tx_of_with(s1.g(), x, tw);
                assert(tw.out.subrange(t.out.len() as int, tw.out.len() as int) =~= bytes);
            }
        }
        proof { if live { reveal(couple::coupled_ghost); couple::glog_rec(self.state.glog.borrow_mut(), self.state.grecvd.borrow_mut(), couple::app_rec(
            qe::Step::Write { id: x, bytes }, post)); } } // [Q8-1] // [port, Q3, ghost]
        proof {
            if live {
                couple::lemma_rel_code(s2, *self.state, post, s1.glog@.consts());
                StreamsState::lemma_coupled_intro(*self.state);
            }
        }
        Ok(written)
    }

    /// Check if this stream was stopped, get the reason if it was
    pub fn stopped(&self) -> Result<Option<VarInt>, ClosedStream> {
        match self.state.send.get(&self.id).as_ref() {
            Some(Some(s)) => Ok(s.stop_reason),
            Some(None) => Ok(None),
            None => Err(ClosedStream { _private: () }),
        }
    }

    /// Finish a send stream, signalling that no more data will be sent.
    ///
    /// If this fails, no [`StreamEvent::Finished`] will be generated.
    ///
    /// [`StreamEvent::Finished`]: crate::ports::quinn::StreamEvent::Finished
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn finish(&mut self) -> (r: Result<(), FinishError>)
        requires old(self).ok(), old(self).may_close(),
        ensures
            final(self).ok(),
            // [Q3] the spec's `Finish` on success, nothing on an error
            old(self).coupled_live() ==> final(self).coupled_live() && match r {
                Ok(_) => final(self).logged_app(old(self), qe::Step::Finish { id: couple::sid(old(self).spec_id()) }),
                Err(_) => final(self).gsame(old(self)),
            },
    {
        let ghost live = old(self).coupled_live();
        let max_send_data = self.state.max_send_data(self.id);
        let ghost s1 = *self.state;
        proof { if live { StreamsState::lemma_live_same_forall(s1); } }
        // [port, Q2] the closure's specification (an annotation)
        let stream = self
            .state
            .send
            .get_mut(&self.id)
            .ok_or(FinishError::ClosedStream)?
            .get_or_insert_with(|| -> (r: Box<Send>)
                ensures r.wf(), r.state == SendState::Ready, r.pending.spec_buffered() == 0, !r.connection_blocked,
                    r.max_data == vi(max_send_data), r.pending.spec_offset() == 0, r.pending.spec_unsent() == 0,
                    r.stop_reason is None, forall|y: u64| !#[trigger] r.pending.spec_lost(y),
                    r.pending.spec_data() == Seq::<u8>::empty(), r.pending.spec_base() == 0,
            { Send::new(max_send_data) });

        let was_pending = stream.is_pending();
        proof { lemma_map_sum_insert(s1.send@, buffered_fn(), self.id, Some(*stream)); }
        let ghost b0 = *stream;
        let ghost x = couple::sid(self.id);
        let ghost t = qe::tx_of(s1.g(), x);
        proof {
            if live {
                // the slot now holds `b0` (a new part, or the old one), which reads as the spec's part
                StreamsState::lemma_coupled_parts(s1);
                couple::lemma_rel_tx_held(s1, s1.g(), s1.glog@.consts(), self.id);
                couple::lemma_slot_part(s1, s1.g(), s1.glog@.consts(), self.id, *b0);
                StreamsState::lemma_live_tx_forall(s1, self.id, Some(b0));
            }
        }
        stream.finish()?;
        if !was_pending {
            self.state.pending.push_pending(self.id, stream.priority);
        }
        proof { lemma_map_sum_insert(s1.send@, buffered_fn(), self.id, self.state.send@[self.id]); }
        // [port, Q3, ghost] the spec's `Finish`
        let ghost tf = qe::Tx { fin: true, ..t };
        let ghost post = qe::with_tx(s1.g(), x, tf);
        let ghost s2 = *self.state;
        proof {
            if live {
                couple::lemma_rel_tx_update(s1, s2, self.id, s1.g(), s1.glog@.consts(), tf);
                assert(qe::endpoint_step(s1.glog@.consts(), s1.g(), post, None, None, qe::Step::Finish { id: x }));
                couple::lemma_log_app(s1.glog@.start(), s1.glog@.consts(), s1.glog@@, s1.g(), qe::Step::Finish { id: x }, post);
            }
        }
        proof { if live { reveal(couple::coupled_ghost); couple::glog_rec(self.state.glog.borrow_mut(), self.state.grecvd.borrow_mut(), couple::app_rec(
            qe::Step::Finish { id: x }, post)); } } // [Q8-1] // [port, Q3, ghost]
        proof {
            if live {
                couple::lemma_rel_code(s2, *self.state, post, s1.glog@.consts());
                StreamsState::lemma_coupled_intro(*self.state);
            }
        }

        Ok(())
    }

    /// Abandon transmitting data on a stream
    ///
    /// # Panics
    /// - when applied to a receive stream
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn reset(&mut self, error_code: VarInt) -> (r: Result<(), ClosedStream>)
        requires old(self).ok(), old(self).may_close(),
        ensures
            final(self).ok(),
            // [Q3] the spec's `Reset` (final size: the bytes written) on success, nothing on an error
            old(self).coupled_live() ==> final(self).coupled_live() && match r {
                Ok(_) => final(self).logged_app(old(self), qe::Step::Reset { id: couple::sid(old(self).spec_id()),
                    final_size: qe::tx_of(old(self).spec_g(), couple::sid(old(self).spec_id())).out.len() }),
                Err(_) => final(self).gsame(old(self)),
            },
    {
        let ghost live = old(self).coupled_live();
        let max_send_data = self.state.max_send_data(self.id);
        let ghost s1 = *self.state;
        proof { if live { StreamsState::lemma_live_same_forall(s1); } }
        // [port, Q2] the closure's specification (an annotation)
        let stream = self
            .state
            .send
            .get_mut(&self.id)
            .ok_or(ClosedStream { _private: () })?
            .get_or_insert_with(|| -> (r: Box<Send>)
                ensures r.wf(), r.state == SendState::Ready, r.pending.spec_buffered() == 0, !r.connection_blocked,
                    r.max_data == vi(max_send_data), r.pending.spec_offset() == 0, r.pending.spec_unsent() == 0,
                    r.stop_reason is None, forall|y: u64| !#[trigger] r.pending.spec_lost(y),
                    r.pending.spec_data() == Seq::<u8>::empty(), r.pending.spec_base() == 0,
            { Send::new(max_send_data) });

        let ghost b0 = *stream;
        let ghost x = couple::sid(self.id);
        let ghost t = qe::tx_of(s1.g(), x);
        proof {
            if live {
                StreamsState::lemma_coupled_parts(s1);
                couple::lemma_rel_tx_held(s1, s1.g(), s1.glog@.consts(), self.id);
                couple::lemma_slot_part(s1, s1.g(), s1.glog@.consts(), self.id, *b0);
                StreamsState::lemma_live_tx_forall(s1, self.id, Some(b0));
            }
        }
        if matches!(stream.state, SendState::ResetSent) {
            // Redundant reset call
            return Err(ClosedStream { _private: () });
        }

        // Restore the portion of the send window consumed by the data that we aren't about to
        // send. We leave flow control alone because the peer's responsible for issuing additional
        // credit based on the final offset communicated in the RESET_STREAM frame we send.
        proof { if s1.send@[self.id] is Some { lemma_map_sum_remove(s1.send@, buffered_fn(), self.id); } }
        self.state.buffered_data -= stream.pending.buffered();
        stream.reset();
        self.pending.reset_stream.push((self.id, error_code));
        proof { lemma_map_sum_insert(s1.send@, buffered_fn(), self.id, self.state.send@[self.id]); }
        // [port, Q3, ghost] the spec's `Reset`, with the bytes written as the final size
        let ghost fs = t.out.len();
        let ghost tr = qe::Tx { reset: Some(fs), sent_hw: fs, ..t };
        let ghost post = qe::with_tx(s1.g(), x, tr);
        let ghost s2 = *self.state;
        proof {
            if live {
                couple::lemma_reset_step(s1, s1.g(), s1.glog@.consts(), self.id, *b0);
                assert(t.out.subrange(fs as int, fs as int) =~= Seq::<u8>::empty());
                couple::lemma_rel_tx_update(s1, s2, self.id, s1.g(), s1.glog@.consts(), tr);
                couple::lemma_log_app(s1.glog@.start(), s1.glog@.consts(), s1.glog@@, s1.g(), qe::Step::Reset { id: x, final_size: fs }, post);
            }
        }
        proof { if live { reveal(couple::coupled_ghost); couple::glog_rec(self.state.glog.borrow_mut(), self.state.grecvd.borrow_mut(), couple::app_rec(
            qe::Step::Reset { id: x, final_size: fs }, post)); } } // [Q8-1] // [port, Q3, ghost]
        proof {
            if live {
                couple::lemma_rel_code(s2, *self.state, post, s1.glog@.consts());
                StreamsState::lemma_coupled_intro(*self.state);
            }
        }

        // Don't reopen an already-closed stream we haven't forgotten yet
        Ok(())
    }

    /// Set the priority of a stream
    ///
    /// # Panics
    /// - when applied to a receive stream
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn set_priority(&mut self, priority: i32) -> (r: Result<(), ClosedStream>)
        requires old(self).ok(),
        ensures
            final(self).ok(),
            // [Q3] no step (the priority is not in the view)
            old(self).coupled_live() ==> final(self).coupled_live() && final(self).gsame(old(self)),
    {
        let ghost live = old(self).coupled_live();
        let max_send_data = self.state.max_send_data(self.id);
        let ghost s1 = *self.state;
        proof { if live { StreamsState::lemma_live_same_forall(s1); } }
        // [port, Q2] the closure's specification (an annotation)
        let stream = self
            .state
            .send
            .get_mut(&self.id)
            .ok_or(ClosedStream { _private: () })?
            .get_or_insert_with(|| -> (r: Box<Send>)
                ensures r.wf(), r.state == SendState::Ready, r.pending.spec_buffered() == 0, !r.connection_blocked,
                    r.max_data == vi(max_send_data), r.pending.spec_offset() == 0, r.pending.spec_unsent() == 0,
                    r.stop_reason is None, forall|y: u64| !#[trigger] r.pending.spec_lost(y),
                    r.pending.spec_data() == Seq::<u8>::empty(), r.pending.spec_base() == 0,
            { Send::new(max_send_data) });

        let ghost b0 = *stream;
        proof {
            if live {
                StreamsState::lemma_coupled_parts(s1);
                couple::lemma_rel_tx_held(s1, s1.g(), s1.glog@.consts(), self.id);
                couple::lemma_slot_part(s1, s1.g(), s1.glog@.consts(), self.id, *b0);
                StreamsState::lemma_live_tx_view_forall(s1, self.id);
            }
        }
        stream.priority = priority;
        proof { lemma_map_sum_insert(s1.send@, buffered_fn(), self.id, self.state.send@[self.id]); }
        Ok(())
    }

    /// Get the priority of a stream
    ///
    /// # Panics
    /// - when applied to a receive stream
    // [port, Q2, QT4] one call chain (`get(..).ok_or(..)?` then `as_ref().map(..).unwrap_or_default()`), a `&self`
    // query; trusted with no specification
    #[verifier::external_body]
    pub fn priority(&self) -> Result<i32, ClosedStream> {
        let stream = self
            .state
            .send
            .get(&self.id)
            .ok_or(ClosedStream { _private: () })?;

        Ok(stream.as_ref().map(|s| s.priority).unwrap_or_default())
    }
}

} // verus!

verus! {

/// A queue of streams with pending outgoing data, sorted by priority
// [port, Q2] opaque to Verus: the scheduling order is not a safety property
#[verifier::external_body]
struct PendingStreamsQueue {
    streams: BinaryHeap<PendingStream>,
    /// The next stream to write out. This is `Some` when `TransportConfig::send_fairness(false)` and writing a stream is
    /// interrupted while the stream still has some pending data. See `reinsert_pending()`.
    next: Option<PendingStream>,
    /// A monotonically decreasing counter, used to implement round-robin scheduling for streams of the same priority.
    /// Underflowing is not a practical concern, as it is initialized to u64::MAX and only decremented by 1 in `push_pending`
    recency: u64,
}

assume_specification[ PendingStreamsQueue::new ]() -> PendingStreamsQueue;

// [port, Q2] trusted, no specification needed (the queue's order is scheduling only); its body decrements a counter
// that starts at `u64::MAX`, once per push (1a: fewer than 2^64 pushes on a connection)
assume_specification[ PendingStreamsQueue::push_pending ](q: &mut PendingStreamsQueue, id: StreamId, priority: i32);

// [port, Q2] trusted, no specification needed (the queue's order is scheduling only)
assume_specification[ PendingStreamsQueue::clear ](q: &mut PendingStreamsQueue);

// [port, Q2] trusted, no specification needed (scheduling only)
assume_specification[ PendingStreamsQueue::pop ](q: &mut PendingStreamsQueue) -> Option<PendingStream>;

// [port, Q2] trusted, no specification needed (scheduling only); its body asserts that no stream is held back, which
// holds where the core calls it: right after `pop` took the held-back one
assume_specification[ PendingStreamsQueue::reinsert_pending ](q: &mut PendingStreamsQueue, id: StreamId, priority: i32);

} // verus!

impl PendingStreamsQueue {
    fn new() -> Self {
        Self {
            streams: BinaryHeap::new(),
            next: None,
            recency: u64::MAX,
        }
    }

    /// Reinsert a stream that was pending and still contains unsent data.
    fn reinsert_pending(&mut self, id: StreamId, priority: i32) {
        assert!(self.next.is_none());

        self.next = Some(PendingStream {
            priority,
            recency: self.recency, // the value here doesn't really matter
            id,
        });
    }

    /// Push a pending stream ID with the given priority, queued after any already-queued streams for the priority
    fn push_pending(&mut self, id: StreamId, priority: i32) {
        // Note that in the case where fairness is disabled, if we have a reinserted stream we don't
        // bump it even if priority > next.priority. In order to minimize fragmentation we
        // always try to complete a stream once part of it has been written.

        // As the recency counter is monotonically decreasing, we know that using its value to sort this stream will queue it
        // after all other queued streams of the same priority.
        // This is enough to implement round-robin scheduling for streams that are still pending even after being handled,
        // as in that case they are removed from the `BinaryHeap`, handled, and then immediately reinserted.
        self.recency -= 1;
        self.streams.push(PendingStream {
            priority,
            recency: self.recency,
            id,
        });
    }

    fn pop(&mut self) -> Option<PendingStream> {
        self.next.take().or_else(|| self.streams.pop())
    }

    fn clear(&mut self) {
        self.next = None;
        self.streams.clear();
    }

    fn iter(&self) -> impl Iterator<Item = &PendingStream> {
        self.next.iter().chain(self.streams.iter())
    }

    #[cfg(test)]
    fn len(&self) -> usize {
        self.streams.len() + self.next.is_some() as usize
    }
}

verus! {

/// The [`StreamId`] of a stream with pending data queued, ordered by its priority and recency
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct PendingStream {
    /// The priority of the stream
    // Note that this field should be kept above the `recency` field, in order for the `Ord` derive to be correct
    // (See https://doc.rust-lang.org/stable/std/cmp/trait.Ord.html#derivable)
    priority: i32,
    /// A tie-breaker for streams of the same priority, used to improve fairness by implementing round-robin scheduling:
    /// Larger values are prioritized, so it is initialised to `u64::MAX`, and when a stream writes data, we know
    /// that it currently has the highest recency value, so it is deprioritized by setting its recency to 1 less than the
    /// previous lowest recency value, such that all other streams of this priority will get processed once before we get back
    /// round to this one
    recency: u64,
    /// The ID of the stream
    // The way this type is used ensures that every instance has a unique `recency` value, so this field should be kept below
    // the `priority` and `recency` fields, so that it does not interfere with the behaviour of the `Ord` derive
    id: StreamId,
}

} // verus!

verus! {

/// Application events about streams
#[derive(Debug, PartialEq, Eq)]
pub enum StreamEvent {
    /// One or more new streams has been opened and can be accepted
    ///
    /// A separate [`StreamEvent::Readable`] is emitted once data arrives.
    Opened {
        /// Directionality for which streams have been opened
        dir: Dir,
    },
    /// A currently open stream likely has data or errors waiting to be read
    Readable {
        /// Which stream is now readable
        id: StreamId,
    },
    /// A formerly write-blocked stream might be ready for a write or have been stopped
    ///
    /// Only generated for streams that are currently open.
    Writable {
        /// Which stream is now writable
        id: StreamId,
    },
    /// A finished stream has been fully acknowledged or stopped
    Finished {
        /// Which stream has been finished
        id: StreamId,
    },
    /// The peer asked us to stop sending on an outgoing stream
    Stopped {
        /// Which stream has been stopped
        id: StreamId,
        /// Error code supplied by the peer
        error_code: VarInt,
    },
    /// At least one new stream of a certain directionality may be opened
    Available {
        /// Directionality for which streams are newly available
        dir: Dir,
    },
}

} // verus!

verus! {

/// Indicates whether a frame needs to be transmitted
///
/// This type wraps around bool and uses the `#[must_use]` attribute in order
/// to prevent accidental loss of the frame transmission requirement.
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq)]
#[must_use = "A frame might need to be enqueued"]
pub struct ShouldTransmit(bool);

impl ShouldTransmit {
    /// Returns whether a frame should be transmitted
    pub fn should_transmit(self) -> bool {
        self.0
    }
}

/// Error indicating that a stream has not been opened or has already been finished or reset
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct ClosedStream {
    _private: (),
}

} // verus!

impl From<ClosedStream> for io::Error {
    fn from(x: ClosedStream) -> Self {
        Self::new(io::ErrorKind::NotConnected, x)
    }
}

verus! {

#[derive(Debug, Copy, Clone, Eq, PartialEq, Structural)] // [port, NT6] `Structural`
enum StreamHalf {
    Send,
    Recv,
}

} // verus!
