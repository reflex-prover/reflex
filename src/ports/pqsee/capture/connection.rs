//! What the flags and sequence numbers of a TCP connection show (RFC 9293
//! §3.5): which sides start with their SYN, whether it is ending, and
//! whether a SYN belongs to it or opens the next one on the same ports.
//!
//! From the crate root, run `verus --crate-type lib src/capture/connection.rs`
//! with Verus 0.2026.12.13.c2ee748 and Rust 1.100.1. Cargo builds the same
//! functions without the specifications. The proofs cover:
//!
//! - a SYN belongs to the connection only if it repeats the number that its
//!   side started with, or if its side is new and no side has sent data;
//! - once a connection is ending, each SYN opens a new one;
//! - the first number of a side, and that a connection is ending, never
//!   change; a packet changes only the facts of its own side;
//! - whether a side is read from its start does not change after its first
//!   packet, which `dnsside.rs` needs.
//!
//! How long two crossing SYNs can be apart, and that a lone SYN-ACK waits
//! for its SYN, are choices. `tcp.rs` keeps the table and the clock.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// One side of a connection.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub struct Side {
    /// The sequence number of the first byte after the SYN, or of the first packet without one.
    /// `None` until this side has sent a packet.
    pub first: Option<u32>,
    /// The first packet of this side was a SYN, so its stream is read from the start.
    pub from_syn: bool,
    /// Saw a SYN-ACK from this side as its first packet (Zeek: ESTABLISHED).
    pub established: bool,
    pub fin: bool,
}

/// The facts of both sides.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub struct Connection {
    pub orig: Side,
    pub resp: Side,
    /// The start of the connection was not captured.
    pub partial: bool,
    /// Both sides have sent a FIN, or one an RST.
    pub closing: bool,
}

/// The parts of a TCP header that count here.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub struct Header {
    pub from_orig: bool,
    pub syn: bool,
    pub ack: bool,
    pub fin: bool,
    pub rst: bool,
    pub seq: u32,
}

/// What a SYN does to the connection on its ports.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Opens {
    Same,
    New,
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn after_syn(seq: u32) -> u32 { ((seq as int + 1) % 4294967296) as u32 }

    impl Connection {
        pub open spec fn side(self, orig: bool) -> Side { if orig { self.orig } else { self.resp } }

        /// What holds after each packet.
        pub open spec fn wf(self) -> bool {
            &&& self.resp.established ==> self.resp.first is Some && self.resp.from_syn
            &&& self.orig.established ==> self.orig.first is Some && self.resp.established
            &&& self.orig.first is Some && self.resp.first is None && !self.orig.from_syn ==> self.partial
            &&& self.resp.first is Some && self.orig.first is None && !self.resp.from_syn ==> self.partial
        }

        pub open spec fn whole(self, orig: bool) -> bool { self.side(orig).from_syn || !self.partial }
    }

    impl Connection {
        /// A client's SYN joins a server's side only if that starts with its SYN-ACK.
        pub open spec fn takes(self, h: Header) -> bool {
            h.syn && !h.ack && h.from_orig && self.orig.first is None && self.resp.first is Some ==> self.resp.established
        }
    }

    /// The side has started, with this number.
    pub open spec fn repeats(c: Connection, h: Header) -> bool {
        c.side(h.from_orig).first == Some(after_syn(h.seq))
    }

    /// The side is new, and nobody has sent data.
    pub open spec fn joins(c: Connection, h: Header, orig_data: bool, resp_data: bool) -> bool {
        c.side(h.from_orig).first is None && !orig_data && !resp_data
    }

    /// The first packet of a side sets its facts, and no later one changes them.
    pub open spec fn started(s: Side, t: Side, h: Header) -> bool {
        &&& t.first == if s.first is Some { s.first } else if h.syn { Some(after_syn(h.seq)) } else { Some(h.seq) }
        &&& t.from_syn == if s.first is Some { s.from_syn } else { h.syn }
        &&& s.first is Some ==> t.established == s.established
        &&& t.fin == (s.fin || h.fin)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Connection {
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.wf(), !r.closing, r.orig.first is None, r.resp.first is None))]
    pub fn new() -> Connection {
        let side = Side { first: None, from_syn: false, established: false, fin: false };
        Connection { orig: side, resp: side, partial: false, closing: false }
    }

    /// Whether the bytes of a side are read from their start.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.whole(orig)))]
    pub fn from_start(&self, orig: bool) -> bool {
        !self.partial || if orig { self.orig.from_syn } else { self.resp.from_syn }
    }

    /// Whether a SYN without an ACK opens a new connection between the same ports, which the
    /// server can do as well as the client. `orig_data` and `resp_data`: the side has sent data.
    /// `recent`: the last packet came so shortly before that the two SYNs can have crossed.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.orig.first is None ==> !orig_data,
            self.resp.first is None ==> !resp_data,
        ensures
            r is Same ==> !self.closing && (repeats(*self, h) || joins(*self, h, orig_data, resp_data)),
            !self.closing && repeats(*self, h) ==> r is Same,
            self.closing ==> r is New,
            r is Same && h.syn ==> self.takes(h),
    ))]
    pub fn opens(&self, h: Header, orig_data: bool, resp_data: bool, recent: bool) -> Opens {
        if self.closing {
            return Opens::New;
        }
        let side = if h.from_orig { &self.orig } else { &self.resp };
        let same = match side.first {
            // Another sequence number: the capture missed the end of this one.
            Some(first) => first == h.seq.wrapping_add(1),
            // Only the SYN-ACK has come, ahead of its SYN, as in a mirrored capture that swaps packets.
            None if h.from_orig => self.resp.established && !resp_data,
            // Only a SYN that crosses the client's on the way opens the same connection.
            None => self.orig.from_syn && !orig_data && recent,
        };
        if same { Opens::Same } else { Opens::New }
    }

    /// Takes in a packet of this connection.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).wf(), old(self).takes(h),
        ensures
            final(self).wf(),
            forall|orig: bool| (#[trigger] old(self).side(orig)).first is Some ==> final(self).whole(orig) == old(self).whole(orig),
            final(self).side(!h.from_orig) == old(self).side(!h.from_orig),
            started(old(self).side(h.from_orig), final(self).side(h.from_orig), h),
            old(self).closing ==> final(self).closing,
            final(self).closing == (old(self).closing || h.rst || (h.fin && final(self).orig.fin && final(self).resp.fin)),
            old(self).side(h.from_orig).first is Some ==> final(self).partial == old(self).partial,
    ))]
    pub fn observe(&mut self, h: Header) {
        let mut side = if h.from_orig { self.orig } else { self.resp };
        let peer = if h.from_orig { self.resp } else { self.orig };
        // TCPSessionAdapter::SetPartialStatus and the inactive-state updates.
        if side.first.is_none() {
            if h.from_orig {
                self.partial = !h.syn || h.ack;
            } else if !self.partial {
                self.partial = !h.syn;
            }
            if h.syn {
                side.established = !h.from_orig && h.ack;
            } else if !h.fin && !h.rst && h.ack && peer.established {
                side.established = true;
                self.partial = false;
            }
            side.from_syn = h.syn;
            side.first = Some(if h.syn { h.seq.wrapping_add(1) } else { h.seq });
        }
        if h.fin {
            side.fin = true;
        }
        if h.rst || (h.fin && side.fin && peer.fin) {
            self.closing = true;
        }
        if h.from_orig {
            self.orig = side;
        } else {
            self.resp = side;
        }
    }
}
