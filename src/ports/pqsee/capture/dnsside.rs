//! Where to start reading the two sides of a DNS connection over TCP
//! (RFC 1035 §4.2.2) whose SYN is missing.
//!
//! From the crate root, run `verus --crate-type lib src/capture/dnsside.rs`
//! with Verus 0.2026.12.13.c2ee748 and Rust 1.100.1. Cargo builds the same
//! functions without the specifications. The proofs cover:
//!
//! - a step on one side leaves the other side as it was;
//! - the parser gets a side from its first byte without a gap, or nothing;
//! - a side that is read stays read, and a skipped side stays skipped;
//! - the decision depends on the first bytes only, however they are split
//!   into packets, and at most seven bytes wait for it.
//!
//! That a message starts where its first eight bytes look like one is a
//! judgment, not a theorem. `tcp.rs` hands over the bytes in order and stops
//! the parser when the server's side is skipped.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// One side of the connection.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub enum Side {
    /// The first bytes, too few to tell.
    Unknown(Vec<u8>),
    /// It starts at a message, so it is read.
    Read,
    /// It starts inside a message.
    Skip,
}

/// What to do with the bytes of a packet.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub enum Step {
    /// Wait for more.
    Hold,
    /// Hand these to the parser.
    Feed(Vec<u8>),
    /// Leave them out.
    Drop,
}

/// The client's side and the server's.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct Sides {
    client: Side,
    server: Side,
}

#[cfg(verus_keep_ghost)]
verus! {
    /// Whether byte `i` of a stream can belong to the start of a message: a length of at least a
    /// header, an ID, flags that show a query or a response, and a question count of 0 or 1.
    pub open spec fn fits(h: Seq<u8>, i: int, client: bool) -> bool {
        if i == 1 { h[0] as int * 256 + h[1] as int >= 12 }
        else if i == 4 { (h[4] < 128) == client && (h[4] as int / 8) % 16 <= 6 }
        else if i == 5 { (h[5] as int / 64) % 2 == 0 }
        else if i == 6 { h[6] == 0 }
        else if i == 7 { h[7] <= 1 }
        else { true }
    }

    pub open spec fn may_start(h: Seq<u8>, client: bool) -> bool {
        forall|i: int| 0 <= i < h.len() && i < 8 ==> #[trigger] fits(h, i, client)
    }

    /// `None` while the bytes are too few to tell.
    pub open spec fn starts(h: Seq<u8>, client: bool) -> Option<bool> {
        if !may_start(h, client) { Some(false) } else if h.len() < 8 { None } else { Some(true) }
    }

    /// More bytes do not change a decision.
    pub proof fn decided(h: Seq<u8>, more: Seq<u8>, client: bool)
        ensures starts(h, client) is Some ==> starts(h + more, client) == starts(h, client),
    {
        let all = h + more;
        assert forall|i: int| 0 <= i < h.len() && i < 8 implies fits(all, i, client) == #[trigger] fits(h, i, client) by {
            assert(all[i] == h[i]);
            assert(all[0] == h[0]);
        }
        if !may_start(h, client) {
            let i = choose|i: int| 0 <= i < h.len() && i < 8 && !#[trigger] fits(h, i, client);
            assert(!fits(all, i, client));
        } else if h.len() >= 8 {
            assert forall|i: int| 0 <= i < all.len() && i < 8 implies #[trigger] fits(all, i, client) by {
                assert(fits(h, i, client));
            }
        }
    }

    /// A side after all its bytes `b`, where `known` says that they start at a message.
    pub open spec fn after(s: Side, b: Seq<u8>, known: bool, client: bool) -> bool {
        match s {
            Side::Unknown(h) => h@ == b && (b.len() > 0 ==> !known) && starts(b, client) is None,
            Side::Read => known || starts(b, client) == Some(true),
            Side::Skip => !known && starts(b, client) == Some(false),
        }
    }

    /// The bytes that the parser has of a side: all or none.
    pub open spec fn fed(s: Side, b: Seq<u8>) -> Seq<u8> {
        if s is Read { b } else { Seq::empty() }
    }

    pub open spec fn given(r: Step) -> Seq<u8> {
        match r { Step::Feed(b) => b@, _ => Seq::empty() }
    }

    impl Sides {
        pub closed spec fn of(self, client: bool) -> Side {
            if client { self.client } else { self.server }
        }
    }
}

/// Whether a stream from one side starts with a DNS message: `None` while `h` is too short to tell.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == starts(h@, client)))]
pub fn dns_start(h: &[u8], client: bool) -> Option<bool> {
    let n = h.len();
    let start = (n < 2 || h[0] as usize * 256 + h[1] as usize >= 12)
        && (n < 5 || ((h[4] < 128) == client && (h[4] / 8) % 16 <= 6))
        && (n < 6 || (h[5] / 64) % 2 == 0)
        && (n < 7 || h[6] == 0)
        && (n < 8 || h[7] <= 1);
    #[cfg(verus_keep_ghost)]
    proof! {
        if start {
            assert forall|i: int| 0 <= i < h@.len() && i < 8 implies #[trigger] fits(h@, i, client) by {}
        } else {
            assert(n >= 2 && !fits(h@, 1, client) || n >= 5 && !fits(h@, 4, client) || n >= 6 && !fits(h@, 5, client)
                || n >= 7 && !fits(h@, 6, client) || n >= 8 && !fits(h@, 7, client));
        }
    }
    if !start {
        Some(false)
    } else if n < 8 {
        None
    } else {
        Some(true)
    }
}

/// The next bytes of one side. `known`: its SYN was captured, so it starts at a message.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    with Ghost(b): Ghost<Seq<u8>>
    requires after(*old(side), b, known, client), chunk@.len() > 0,
    ensures
        after(*final(side), b + chunk@, known, client),
        fed(*final(side), b + chunk@) == fed(*old(side), b) + given(r),
        *old(side) is Read ==> *final(side) is Read,
        *old(side) is Skip ==> *final(side) is Skip,
        r is Hold <==> *final(side) is Unknown,
        r is Drop <==> *final(side) is Skip,
        *final(side) matches Side::Unknown(h) ==> h@.len() < 8,
))]
fn step(side: &mut Side, known: bool, client: bool, chunk: Vec<u8>) -> Step {
    #[cfg(verus_keep_ghost)]
    proof! { decided(b, chunk@, client); }
    match side {
        Side::Read => Step::Feed(chunk),
        Side::Skip => Step::Drop,
        Side::Unknown(head) => {
            let mut bytes = Vec::new();
            bytes.append(head);
            let mut rest = chunk;
            bytes.append(&mut rest);
            #[cfg(verus_keep_ghost)]
            proof! { assert(bytes@ =~= b + chunk@); }
            if known {
                *side = Side::Read;
                return Step::Feed(bytes);
            }
            match dns_start(bytes.as_slice(), client) {
                None => {
                    *side = Side::Unknown(bytes);
                    Step::Hold
                }
                Some(true) => {
                    *side = Side::Read;
                    Step::Feed(bytes)
                }
                Some(false) => {
                    *side = Side::Skip;
                    Step::Drop
                }
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Sides {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures forall|client: bool, known: bool| #[trigger] after(r.of(client), Seq::empty(), known, client),
    ))]
    pub fn new() -> Sides {
        Sides { client: Side::Unknown(Vec::new()), server: Side::Unknown(Vec::new()) }
    }

    /// The next bytes of one side. `known`: its SYN was captured, so it starts at a message.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        with Ghost(b): Ghost<Seq<u8>>
        requires after(old(self).of(client), b, known, client), chunk@.len() > 0,
        ensures
            final(self).of(!client) == old(self).of(!client),
            after(final(self).of(client), b + chunk@, known, client),
            fed(final(self).of(client), b + chunk@) == fed(old(self).of(client), b) + given(r),
            old(self).of(client) is Read ==> final(self).of(client) is Read,
            old(self).of(client) is Skip ==> final(self).of(client) is Skip,
            r is Hold <==> final(self).of(client) is Unknown,
            r is Drop <==> final(self).of(client) is Skip,
            final(self).of(client) matches Side::Unknown(h) ==> h@.len() < 8,
    ))]
    pub fn deliver(&mut self, client: bool, known: bool, chunk: Vec<u8>) -> Step {
        let side = if client { &mut self.client } else { &mut self.server };
        #[cfg_attr(verus_keep_ghost, verus_spec(with Ghost(b)))]
        step(side, known, client, chunk)
    }
}
