// [port, seeded] quinn-proto `src/connection/streams/send.rs` at the pin (third_party/quinn.lock), by scripts/port_seed_quinn.py.
use crate::ports::quinn::shims::bytes::Bytes;

use crate::ports::quinn::{VarInt, connection::send_buffer::SendBuffer, frame};
use crate::ports::quinn::support_specs::{vi, varint_bound, axiom_varint_bound};

use vstd::prelude::*;

verus! {

broadcast use axiom_varint_bound;

#[derive(Debug)]
pub(super) struct Send {
    pub(super) max_data: u64,
    pub(super) state: SendState,
    pub(super) pending: SendBuffer,
    pub(super) priority: i32,
    /// Whether a frame containing a FIN bit must be transmitted, even if we don't have any new data
    pub(super) fin_pending: bool,
    /// Whether this stream is in the `connection_blocked` list of `Streams`
    pub(super) connection_blocked: bool,
    /// Value of `max_data` for which a `STREAM_DATA_BLOCKED` frame was most recently queued
    ///
    /// A new frame is only queued once the peer has raised the limit.
    pub(super) data_blocked_limit: Option<u64>,
    /// The reason the peer wants us to stop, if `STOP_SENDING` was received
    pub(super) stop_reason: Option<VarInt>,
}

impl Send {
    /// [port, Q2] The send part's invariant: its buffer is consistent, and what was written lies within the peer's
    /// stream-level credit, itself below 2^62 (P4's per-stream half).
    pub(super) open spec fn wf(&self) -> bool {
        &&& self.pending.wf()
        &&& self.pending.spec_offset() <= self.max_data
        &&& self.max_data < varint_bound()
        // a reset stream keeps nothing unacknowledged and owes no FIN (`reset` discards its buffer)
        &&& (self.state == SendState::ResetSent ==> self.pending.spec_unacked() == 0 && !self.fin_pending)
    }

    pub(super) fn new(max_data: VarInt) -> (r: Box<Self>)
        ensures
            r.wf(), r.max_data == vi(max_data), r.state == SendState::Ready, r.pending.spec_offset() == 0,
            r.pending.spec_unsent() == 0, r.pending.spec_buffered() == 0, r.stop_reason is None,
            !r.connection_blocked, forall|y: u64| !#[trigger] r.pending.spec_lost(y),
            r.pending.spec_data() == Seq::<u8>::empty(), r.pending.spec_base() == 0,
    {
        Box::new(Self {
            max_data: max_data.into(),
            state: SendState::Ready,
            pending: SendBuffer::new(),
            priority: 0,
            fin_pending: false,
            connection_blocked: false,
            data_blocked_limit: None,
            stop_reason: None,
        })
    }

    /// Whether the stream has been reset
    pub(super) fn is_reset(&self) -> (r: bool)
        ensures r == (self.state == SendState::ResetSent),
    {
        matches!(self.state, SendState::ResetSent)
    }

    pub(super) fn finish(&mut self) -> (r: Result<(), FinishError>)
        requires old(self).wf(),
        ensures self.wf(), self.connection_blocked == old(self).connection_blocked, self.pending == old(self).pending, self.max_data == old(self).max_data,
            r is Err ==> *self == *old(self), self.state != SendState::ResetSent || old(self).state == SendState::ResetSent,
            r is Ok ==> old(self).state == SendState::Ready && self.state is DataSent,
            self.stop_reason == old(self).stop_reason,
    {
        if let Some(error_code) = self.stop_reason {
            Err(FinishError::Stopped(error_code))
        } else if self.state == SendState::Ready {
            self.state = SendState::DataSent {
                finish_acked: false,
            };
            self.fin_pending = true;
            Ok(())
        } else {
            Err(FinishError::ClosedStream)
        }
    }

    pub(super) fn write<S: BytesSource>(
        &mut self,
        source: &mut S,
        limit: u64,
    ) -> (r: Result<Written, WriteError>)
        requires old(self).wf(), old(source).count() <= usize::MAX,
        ensures
            self.wf(), self.connection_blocked == old(self).connection_blocked, self.max_data == old(self).max_data, self.state == old(self).state,
            self.stop_reason == old(self).stop_reason,
            self.pending.spec_unsent() == old(self).pending.spec_unsent(),
            self.pending.spec_base() == old(self).pending.spec_base(),
            forall|y: u64| #[trigger] self.pending.spec_lost(y) == old(self).pending.spec_lost(y),
            match r {
                Ok(w) => self.pending.spec_offset() == old(self).pending.spec_offset() + w.bytes
                    && self.pending.spec_buffered() == old(self).pending.spec_buffered() + w.bytes && w.bytes <= limit
                    // [port, Q3] a writable stream; the bytes held grow by the bytes written
                    && old(self).state == SendState::Ready
                    && self.pending.spec_data().len() == old(self).pending.spec_data().len() + w.bytes
                    && self.pending.spec_data().subrange(0, old(self).pending.spec_data().len() as int)
                        == old(self).pending.spec_data()
                    // [port, Q3] the bytes taken are the source's first `w.bytes`
                    && w.bytes <= old(source).rest().len()
                    && self.pending.spec_data().subrange(old(self).pending.spec_data().len() as int,
                        self.pending.spec_data().len() as int) == old(source).rest().subrange(0, w.bytes as int),
                Err(_) => self.pending == old(self).pending,
            },
    {
        if !self.is_writable() {
            return Err(WriteError::ClosedStream);
        }
        if let Some(error_code) = self.stop_reason {
            return Err(WriteError::Stopped(error_code));
        }
        let budget = self.max_data - self.pending.offset();
        if budget == 0 {
            return Err(WriteError::Blocked);
        }
        let mut limit = limit.min(budget) as usize;

        let mut result = Written::default();
        let ghost limit0 = limit;
        let ghost count0 = source.count();
        let ghost mut wb: Seq<u8> = Seq::empty(); // [port, Q3, ghost] the bytes written so far
        loop
            invariant
                self.pending.spec_data() == old(self).pending.spec_data() + wb, wb.len() == result.bytes,
                wb.len() <= old(source).rest().len(), wb == old(source).rest().subrange(0, wb.len() as int),
                source.rest() == old(source).rest().subrange(wb.len() as int, old(source).rest().len() as int),
                self.pending.wf(), self.pending.spec_offset() <= self.max_data, self.max_data < varint_bound(),
                self.max_data == old(self).max_data, self.state == old(self).state,
                self.stop_reason == old(self).stop_reason, self.connection_blocked == old(self).connection_blocked,
                self.pending.spec_unsent() == old(self).pending.spec_unsent(),
                self.pending.spec_base() == old(self).pending.spec_base(),
                forall|y: u64| #[trigger] self.pending.spec_lost(y) == old(self).pending.spec_lost(y),
                self.pending.spec_offset() == old(self).pending.spec_offset() + result.bytes,
                self.pending.spec_buffered() == old(self).pending.spec_buffered() + result.bytes,
                result.bytes + limit == limit0,
                old(self).pending.spec_offset() + limit0 <= self.max_data,
                result.chunks + source.count() == count0, count0 <= usize::MAX,
            decreases limit,
        {
            let (chunk, chunks_consumed) = source.pop_chunk(limit);
            result.chunks += chunks_consumed;
            result.bytes += chunk.len();

            if chunk.is_empty() {
                break;
            }

            limit -= chunk.len();
            proof {
                let r0 = old(source).rest();
                assert(wb + chunk@ =~= r0.subrange(0, (wb.len() + chunk@.len()) as int));
                wb = wb + chunk@;
            } // [port, Q3, ghost]
            self.pending.write(chunk);
        }
        proof {
            assert(self.pending.spec_data().subrange(0, old(self).pending.spec_data().len() as int)
                =~= old(self).pending.spec_data());
            assert(self.pending.spec_data().subrange(old(self).pending.spec_data().len() as int,
                self.pending.spec_data().len() as int) =~= wb);
        }

        Ok(result)
    }

    /// Update stream state due to a reset sent by the local application
    pub(super) fn reset(&mut self)
        requires old(self).wf(),
        ensures
            self.wf(), self.connection_blocked == old(self).connection_blocked, self.max_data == old(self).max_data,
            self.pending.spec_offset() == old(self).pending.spec_offset(), self.stop_reason == old(self).stop_reason,
            old(self).state != SendState::ResetSent ==> self.state == SendState::ResetSent
                && self.pending.spec_buffered() == 0 && (forall|y: u64| !#[trigger] self.pending.spec_lost(y))
                && self.pending.spec_data() == Seq::<u8>::empty()
                && self.pending.spec_base() == self.pending.spec_offset() as int,
            old(self).state == SendState::ResetSent ==> self.pending == old(self).pending && self.state == old(self).state,
    {
        use SendState::*;
        if let DataSent { .. } | Ready = self.state {
            self.state = ResetSent;
            self.pending.discard();
            self.fin_pending = false;
        }
    }

    /// Handle STOP_SENDING
    ///
    /// Returns true if the stream was stopped due to this frame, and false
    /// if it had been stopped before
    pub(super) fn try_stop(&mut self, error_code: VarInt) -> (r: bool)
        requires old(self).wf(),
        ensures self.wf(), self.connection_blocked == old(self).connection_blocked, self.pending == old(self).pending, self.max_data == old(self).max_data,
            self.state == old(self).state, self.stop_reason is Some,
    {
        if self.stop_reason.is_none() {
            self.stop_reason = Some(error_code);
            true
        } else {
            false
        }
    }

    /// Returns whether the stream has been finished and all data has been acknowledged by the peer
    pub(super) fn ack(&mut self, frame: frame::StreamMeta) -> (r: bool)
        requires
            old(self).wf(),
            // [host contract] (send_buffer.rs): the acknowledged range was sent and is not queued for retransmission
            frame.offsets.end <= old(self).pending.spec_unsent(),
            forall|y: u64| frame.offsets.start <= y && y < frame.offsets.end ==> !#[trigger] old(self).pending.spec_lost(y),
        ensures
            self.wf(), self.connection_blocked == old(self).connection_blocked, self.max_data == old(self).max_data,
            self.stop_reason == old(self).stop_reason,
            self.pending.spec_offset() == old(self).pending.spec_offset(),
            self.pending.spec_unsent() == old(self).pending.spec_unsent(),
            self.pending.spec_buffered() <= old(self).pending.spec_buffered(),
            forall|y: u64| #[trigger] self.pending.spec_lost(y) == old(self).pending.spec_lost(y),
            // [port, Q3] the acknowledged prefix leaves the bytes held
            self.pending.spec_base() >= old(self).pending.spec_base(),
            self.pending.spec_data() == old(self).pending.spec_data().subrange(
                self.pending.spec_base() - old(self).pending.spec_base(), old(self).pending.spec_data().len() as int),
            (self.state == SendState::Ready) == (old(self).state == SendState::Ready),
            (self.state == SendState::ResetSent) == (old(self).state == SendState::ResetSent),
            r ==> self.state != SendState::Ready && self.state != SendState::ResetSent,
    {
        self.pending.ack(frame.offsets);
        match &mut self.state {
            SendState::DataSent { finish_acked } => {
                *finish_acked |= frame.fin;
                *finish_acked && self.pending.is_fully_acked()
            }
            _ => false,
        }
    }

    /// Handle increase to stream-level flow control limit
    ///
    /// Returns whether the stream was unblocked
    pub(super) fn increase_max_data(&mut self, offset: u64) -> (r: bool)
        requires old(self).wf(), offset < varint_bound(),
        ensures self.wf(), self.connection_blocked == old(self).connection_blocked, self.pending == old(self).pending, self.state == old(self).state,
            self.max_data >= old(self).max_data,
            // [port, Q3] raised to `offset` only while `Ready`
            self.max_data == (if offset > old(self).max_data && old(self).state == SendState::Ready { offset } else {
                old(self).max_data }),
            self.stop_reason == old(self).stop_reason, self.fin_pending == old(self).fin_pending,
    {
        if offset <= self.max_data || self.state != SendState::Ready {
            return false;
        }
        let was_blocked = self.pending.offset() == self.max_data;
        self.max_data = offset;
        was_blocked
    }

    pub(super) fn offset(&self) -> (r: u64)
        ensures r == self.pending.spec_offset(),
    {
        self.pending.offset()
    }

    pub(super) fn is_pending(&self) -> bool
        requires self.wf(),
    {
        self.pending.has_unsent_data() || self.fin_pending
    }

    pub(super) fn is_writable(&self) -> (r: bool)
        ensures r == (self.state == SendState::Ready),
    {
        matches!(self.state, SendState::Ready)
    }
}

/// A [`BytesSource`] implementation for `&'a mut [Bytes]`
///
/// The type allows to dequeue [`Bytes`] chunks from an array of chunks, up to
/// a configured limit.
// [port, Q2] the application's byte source (host contract, roadmap §2): opaque to the verifier (a `&mut` field), its
// `pop_chunk` trusted for the trait's specification
#[verifier::external_body]
pub(crate) struct BytesArray<'a> {
    /// The wrapped slice of `Bytes`
    chunks: &'a mut [Bytes],
    /// The amount of chunks consumed from this source
    consumed: usize,
}

pub uninterp spec fn bytes_array_count<'a>(a: &BytesArray<'a>) -> nat;

/// [port, Q3] (host contract, as `pop_chunk`) the bytes the array still holds.
pub uninterp spec fn bytes_array_rest<'a>(a: &BytesArray<'a>) -> Seq<u8>;

impl<'a> BytesArray<'a> {
    #[verifier::external_body]
    pub(crate) fn from_chunks(chunks: &'a mut [Bytes]) -> (r: Self)
        ensures bytes_array_count(&r) == chunks@.len(), bytes_array_count(&r) <= usize::MAX,
            bytes_array_rest(&r) == crate::ports::quinn::connection::send_buffer::seg_bytes(old(chunks)@), // [port, Q3]
    {
        Self {
            chunks,
            consumed: 0,
        }
    }
}

impl BytesSource for BytesArray<'_> {
    open spec fn count(&self) -> nat {
        bytes_array_count(self)
    }

    open spec fn rest(&self) -> Seq<u8> {
        bytes_array_rest(self)
    }

    #[verifier::external_body]
    fn pop_chunk(&mut self, limit: usize) -> (Bytes, usize) {
        // The loop exists to skip empty chunks while still marking them as
        // consumed
        let mut chunks_consumed = 0;

        while self.consumed < self.chunks.len() {
            let chunk = &mut self.chunks[self.consumed];

            if chunk.len() <= limit {
                let chunk = std::mem::take(chunk);
                self.consumed += 1;
                chunks_consumed += 1;
                if chunk.is_empty() {
                    continue;
                }
                return (chunk, chunks_consumed);
            } else if limit > 0 {
                let chunk = chunk.split_to(limit);
                return (chunk, chunks_consumed);
            } else {
                break;
            }
        }

        (Bytes::new(), chunks_consumed)
    }
}

/// A [`BytesSource`] implementation for `&[u8]`
///
/// The type allows to dequeue a single [`Bytes`] chunk, which will be lazily
/// created from a reference. This allows to defer the allocation until it is
/// known how much data needs to be copied.
// [port, Q2] as `BytesArray`
#[verifier::external_body]
pub(crate) struct ByteSlice<'a> {
    /// The wrapped byte slice
    data: &'a [u8],
}

pub uninterp spec fn byte_slice_count<'a>(a: &ByteSlice<'a>) -> nat;

/// [port, Q3] (host contract, as `pop_chunk`) the bytes the slice still holds.
pub uninterp spec fn byte_slice_rest<'a>(a: &ByteSlice<'a>) -> Seq<u8>;

impl<'a> ByteSlice<'a> {
    #[verifier::external_body]
    pub(crate) fn from_slice(data: &'a [u8]) -> (r: Self)
        ensures byte_slice_count(&r) <= 1, byte_slice_rest(&r) == data@, // [port, Q3]
    {
        Self { data }
    }
}

impl BytesSource for ByteSlice<'_> {
    open spec fn count(&self) -> nat {
        byte_slice_count(self)
    }

    open spec fn rest(&self) -> Seq<u8> {
        byte_slice_rest(self)
    }

    #[verifier::external_body]
    fn pop_chunk(&mut self, limit: usize) -> (Bytes, usize) {
        let limit = limit.min(self.data.len());
        if limit == 0 {
            return (Bytes::new(), 0);
        }

        let chunk = Bytes::from(self.data[..limit].to_owned());
        self.data = &self.data[chunk.len()..];

        let chunks_consumed = usize::from(self.data.is_empty());
        (chunk, chunks_consumed)
    }
}

/// A source of one or more buffers which can be converted into `Bytes` buffers on demand
///
/// The purpose of this data type is to defer conversion as long as possible,
/// so that no heap allocation is required in case no data is writable.
pub(super) trait BytesSource {
    /// Returns the next chunk from the source of owned chunks.
    ///
    /// This method will consume parts of the source.
    /// Calling it will yield `Bytes` elements up to the configured `limit`.
    ///
    /// The method returns a tuple:
    /// - The first item is the yielded `Bytes` element. The element will be
    ///   empty if the limit is zero or no more data is available.
    /// - The second item returns how many complete chunks inside the source had
    ///   had been consumed. This can be less than 1, if a chunk inside the
    ///   source had been truncated in order to adhere to the limit. It can also
    ///   be more than 1, if zero-length chunks had been skipped.
    fn pop_chunk(&mut self, limit: usize) -> (r: (Bytes, usize))
        ensures
            // [port, Q2] what the source hands over fits the limit, and it counts down its chunks
            r.0@.len() <= limit,
            r.1 <= old(self).count(),
            self.count() == old(self).count() - r.1,
            // [port, Q3] the chunk is the source's next bytes, in order
            r.0@.len() <= old(self).rest().len(),
            r.0@ == old(self).rest().subrange(0, r.0@.len() as int),
            self.rest() == old(self).rest().subrange(r.0@.len() as int, old(self).rest().len() as int);

    /// [port, Q2] the chunks the source still holds
    spec fn count(&self) -> nat;

    /// [port, Q3] the bytes the source still holds, in order
    spec fn rest(&self) -> Seq<u8>;
}

/// [port, Q2] the derived `Default` of `Written`: both counts zero
pub assume_specification[ <Written as Default>::default ]() -> (r: Written)
    ensures r.bytes == 0, r.chunks == 0;

/// Indicates how many bytes and chunks had been transferred in a write operation
#[derive(Debug, Default, PartialEq, Eq, Clone, Copy)]
#[verifier::external_derive(Default)] // [port, Q2] the derive stays outside verification; its contract is the specification above
pub struct Written {
    /// The amount of bytes which had been written
    pub bytes: usize,
    /// The amount of full chunks which had been written
    ///
    /// If a chunk was only partially written, it will not be counted by this field.
    pub chunks: usize,
}

/// Errors triggered while writing to a send stream
#[derive(Debug, Clone, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum WriteError {
    /// The peer is not able to accept additional data, or the connection is congested.
    ///
    /// If the peer issues additional flow control credit, a [`StreamEvent::Writable`] event will
    /// be generated, indicating that retrying the write might succeed.
    ///
    /// [`StreamEvent::Writable`]: crate::ports::quinn::StreamEvent::Writable
    Blocked,
    /// The peer is no longer accepting data on this stream, and it has been implicitly reset. The
    /// stream cannot be finished or further written to.
    ///
    /// Carries an application-defined error code.
    ///
    /// [`StreamEvent::Finished`]: crate::ports::quinn::StreamEvent::Finished
    Stopped(VarInt),
    /// The stream has not been opened or has already been finished or reset
    ClosedStream,
}

#[derive(Debug, Copy, Clone, Eq, PartialEq, Structural)] // [port, NT6] `Structural`: `==` is structural equality for Verus
pub(super) enum SendState {
    /// Sending new data
    Ready,
    /// Stream was finished; now sending retransmits only
    DataSent { finish_acked: bool },
    /// Sent RESET
    ResetSent,
}

/// Reasons why attempting to finish a stream might fail
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FinishError {
    /// The peer is no longer accepting data on this stream. No
    /// [`StreamEvent::Finished`] event will be emitted for this stream.
    ///
    /// Carries an application-defined error code.
    ///
    /// [`StreamEvent::Finished`]: crate::ports::quinn::StreamEvent::Finished
    Stopped(VarInt),
    /// The stream has not been opened or was already finished or reset
    ClosedStream,
}

} // verus!
