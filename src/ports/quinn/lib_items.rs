// [port, seeded] quinn-proto `src/lib.rs` at the pin (third_party/quinn.lock), by scripts/port_seed_quinn.py.
// [port, seeded] quinn-proto `src/lib.rs`: `Side`, `Dir`, `StreamId` and `MAX_STREAM_COUNT`, verbatim. Included
// into the port root (`mod.rs`), so that crate-private items keep the visibility they have at quinn's root.
use std::{fmt, ops};

use vstd::prelude::*;

// ---- lib.rs lines 171-304
verus! {

/// Whether an endpoint was the initiator of a connection
#[cfg_attr(feature = "arbitrary", derive(Arbitrary))]
#[derive(Debug, Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Structural)] // [port, NT6] `Structural`
pub enum Side {
    /// The initiator of a connection
    Client = 0,
    /// The acceptor of a connection
    Server = 1,
}

impl Side {
    #[inline]
    /// Shorthand for `self == Side::Client`
    pub fn is_client(self) -> bool {
        self == Self::Client
    }

    #[inline]
    /// Shorthand for `self == Side::Server`
    pub fn is_server(self) -> bool {
        self == Self::Server
    }
}

/// [port, Q2] `!` on `Side`, for vstd's operator specification.
impl vstd::std_specs::ops::NotSpecImpl for Side {
    open spec fn obeys_not_spec() -> bool { true }
    open spec fn not_req(self) -> bool { true }
    open spec fn not_spec(self) -> Side {
        match self {
            Side::Client => Side::Server,
            Side::Server => Side::Client,
        }
    }
}

impl ops::Not for Side {
    type Output = Self;
    fn not(self) -> Self {
        match self {
            Self::Client => Self::Server,
            Self::Server => Self::Client,
        }
    }
}

/// Whether a stream communicates data in both directions or only from the initiator
#[cfg_attr(feature = "arbitrary", derive(Arbitrary))]
#[derive(Debug, Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Structural)] // [port, NT6] `Structural`
pub enum Dir {
    /// Data flows in both directions
    Bi = 0,
    /// Data flows only from the stream's initiator
    Uni = 1,
}

impl Dir {
    // [port, QT5] `impl Iterator<Item = Self>` (an array's `iter().cloned()`) -> the port's `DirIter`: the same two
    // items in the same order, with vstd's iterator specification. Every call site is unchanged.
    fn iter() -> (r: DirIter)
        ensures r.next == 0,
    {
        DirIter { next: 0 }
    }
}

/// [port, own, QT5] What `Dir::iter` returns: `Bi`, then `Uni`.
pub struct DirIter {
    pub next: u8,
}

pub open spec fn dir_at(i: int) -> Dir {
    if i == 0 { Dir::Bi } else { Dir::Uni }
}

impl Iterator for DirIter {
    type Item = Dir;
    fn next(&mut self) -> Option<Dir> {
        proof {
            assert(seq![Dir::Bi, Dir::Uni].drop_first() =~= seq![Dir::Uni]);
            assert(seq![Dir::Uni].drop_first() =~= Seq::<Dir>::empty());
        }
        if self.next == 0 {
            self.next = 1;
            Some(Dir::Bi)
        } else if self.next == 1 {
            self.next = 2;
            Some(Dir::Uni)
        } else {
            None
        }
    }
}

impl vstd::std_specs::iter::IteratorSpecImpl for DirIter {
    open spec fn obeys_prophetic_iter_laws(&self) -> bool {
        true
    }

    open spec fn remaining(&self) -> Seq<Dir> {
        if self.next == 0 { seq![Dir::Bi, Dir::Uni] } else if self.next == 1 { seq![Dir::Uni] } else { Seq::empty() }
    }

    open spec fn produces(&self) -> Seq<bool> {
        Seq::new(if self.next == 0 { 2 } else if self.next == 1 { 1 } else { 0 }, |_i: int| true)
    }

    open spec fn decrease(&self) -> Option<nat> {
        Some(if self.next >= 2 { 0 } else { (2 - self.next) as nat })
    }

    open spec fn peek(&self, index: int) -> Option<Dir> {
        if 0 <= index && self.next as int + index < 2 { Some(dir_at(self.next as int + index)) } else { None }
    }
}

} // verus!

impl fmt::Display for Dir {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use Dir::*;
        f.pad(match *self {
            Bi => "bidirectional",
            Uni => "unidirectional",
        })
    }
}

verus! {

/// Identifier for a stream within a particular connection
#[cfg_attr(feature = "arbitrary", derive(Arbitrary))]
#[derive(Debug, Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Structural)] // [port, NT6] `Structural`
#[verifier::external_derive(PartialEq)] // [trusted, Verus 0.2026.12] the derived `==` stays outside verification, as before; `Structural` and
                                         // `axiom_stream_id_concrete_eq` (support_specs.rs) say what it is
pub struct StreamId(u64);

} // verus!

impl fmt::Display for StreamId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let initiator = match self.initiator() {
            Side::Client => "client",
            Side::Server => "server",
        };
        let dir = match self.dir() {
            Dir::Uni => "uni",
            Dir::Bi => "bi",
        };
        write!(
            f,
            "{} {}directional stream {}",
            initiator,
            dir,
            self.index()
        )
    }
}

verus! {

impl StreamId {
    /// [port, Q2] The encoding's three fields (RFC 9000 §2.1), and the value the type holds.
    pub closed spec fn spec_index(self) -> u64 { self.0 >> 2 }
    pub closed spec fn spec_dir(self) -> Dir { if self.0 & 0x2 == 0 { Dir::Bi } else { Dir::Uni } }
    pub closed spec fn spec_initiator(self) -> Side { if self.0 & 0x1 == 0 { Side::Client } else { Side::Server } }
    pub closed spec fn spec_value(self) -> u64 { self.0 }
    /// [port, Q2] The id `new` builds.
    pub closed spec fn spec_new(initiator: Side, dir: Dir, index: u64) -> StreamId {
        StreamId((index << 2) | ((dir as u64) << 1) | (initiator as u64))
    }

    /// Create a new StreamId
    pub fn new(initiator: Side, dir: Dir, index: u64) -> (r: Self)
        requires index < 0x4000_0000_0000_0000,
        ensures
            r == StreamId::spec_new(initiator, dir, index),
            r.spec_index() == index, r.spec_dir() == dir, r.spec_initiator() == initiator,
            index < 0x1000_0000_0000_0000 ==> r.spec_value() < 0x4000_0000_0000_0000,
    {
        let r = Self((index << 2) | ((dir as u64) << 1) | initiator as u64);
        proof {
            let d = dir as u64;
            let s = initiator as u64;
            assert((((index << 2) | (d << 1) | s) >> 2) == index) by (bit_vector)
                requires index < 0x4000_0000_0000_0000u64, d <= 1, s <= 1;
            assert(((((index << 2) | (d << 1) | s) & 2) == 0) == (d == 0)) by (bit_vector)
                requires d <= 1, s <= 1;
            assert(((((index << 2) | (d << 1) | s) & 1) == 0) == (s == 0)) by (bit_vector)
                requires d <= 1, s <= 1;
            assert(index < 0x1000_0000_0000_0000u64 ==> ((index << 2) | (d << 1) | s) < 0x4000_0000_0000_0000u64)
                by (bit_vector)
                requires d <= 1, s <= 1;
        }
        r
    }
    /// Which side of a connection initiated the stream
    pub fn initiator(self) -> (r: Side)
        ensures r == self.spec_initiator(),
    {
        if self.0 & 0x1 == 0 {
            Side::Client
        } else {
            Side::Server
        }
    }
    /// Which directions data flows in
    pub fn dir(self) -> (r: Dir)
        ensures r == self.spec_dir(),
    {
        if self.0 & 0x2 == 0 { Dir::Bi } else { Dir::Uni }
    }
    /// Distinguishes streams of the same initiator and directionality
    pub fn index(self) -> (r: u64)
        ensures r == self.spec_index(),
    {
        self.0 >> 2
    }
}

/// [port, Q2] The fields of `spec_new`.
pub proof fn lemma_spec_new_fields(initiator: Side, dir: Dir, index: u64)
    requires index < 0x4000_0000_0000_0000,
    ensures
        StreamId::spec_new(initiator, dir, index).spec_index() == index,
        StreamId::spec_new(initiator, dir, index).spec_dir() == dir,
        StreamId::spec_new(initiator, dir, index).spec_initiator() == initiator,
        index < 0x1000_0000_0000_0000 ==> StreamId::spec_new(initiator, dir, index).spec_value() < 0x4000_0000_0000_0000,
{
    let d = dir as u64;
    let s = initiator as u64;
    assert((((index << 2) | (d << 1) | s) >> 2) == index) by (bit_vector)
        requires index < 0x4000_0000_0000_0000u64, d <= 1, s <= 1;
    assert(((((index << 2) | (d << 1) | s) & 2) == 0) == (d == 0)) by (bit_vector)
        requires d <= 1, s <= 1;
    assert(((((index << 2) | (d << 1) | s) & 1) == 0) == (s == 0)) by (bit_vector)
        requires d <= 1, s <= 1;
    assert(index < 0x1000_0000_0000_0000u64 ==> ((index << 2) | (d << 1) | s) < 0x4000_0000_0000_0000u64)
        by (bit_vector)
        requires d <= 1, s <= 1;
}

/// [port, Q2] Every id is `spec_new` of its fields; a `VarInt`-sized id has an index below 2^60.
pub proof fn lemma_stream_id_of_fields(id: StreamId)
    ensures
        id == StreamId::spec_new(id.spec_initiator(), id.spec_dir(), id.spec_index()),
        id.spec_value() < 0x4000_0000_0000_0000 ==> id.spec_index() < 0x1000_0000_0000_0000,
{
    let x = id.0;
    assert(x >> 2 < 0x4000_0000_0000_0000u64) by (bit_vector);
    assert(x < 0x4000_0000_0000_0000u64 ==> x >> 2 < 0x1000_0000_0000_0000u64) by (bit_vector);
    lemma_spec_new_fields(id.spec_initiator(), id.spec_dir(), id.spec_index());
    lemma_stream_id_fields(id, StreamId::spec_new(id.spec_initiator(), id.spec_dir(), id.spec_index()));
}

/// [port, Q2] Two ids with the same fields are the same id.
pub proof fn lemma_stream_id_fields(a: StreamId, b: StreamId)
    requires a.spec_index() == b.spec_index(), a.spec_dir() == b.spec_dir(), a.spec_initiator() == b.spec_initiator(),
    ensures a == b,
{
    let x = a.0;
    let y = b.0;
    assert(x == y) by (bit_vector)
        requires x >> 2 == y >> 2, (x & 2 == 0) == (y & 2 == 0), (x & 1 == 0) == (y & 1 == 0);
}

} // verus!

impl From<StreamId> for VarInt {
    fn from(x: StreamId) -> Self {
        unsafe { Self::from_u64_unchecked(x.0) }
    }
}

impl From<VarInt> for StreamId {
    fn from(v: VarInt) -> Self {
        Self(v.0)
    }
}

impl From<StreamId> for u64 {
    fn from(x: StreamId) -> Self {
        x.0
    }
}

impl coding::Codec for StreamId {
    fn decode<B: crate::ports::quinn::shims::bytes::Buf>(buf: &mut B) -> coding::Result<Self> {
        VarInt::decode(buf).map(|x| Self(x.into_inner()))
    }
    fn encode<B: crate::ports::quinn::shims::bytes::BufMut>(&self, buf: &mut B) {
        VarInt::from_u64(self.0).unwrap().encode(buf);
    }
}

// ---- lib.rs lines 336-337
verus! {

/// Maximum number of streams that can be uniquely identified by a stream ID
const MAX_STREAM_COUNT: u64 = 1 << 60;

/// [port, Q2] The constant's value, for the solver.
proof fn lemma_max_stream_count()
    ensures MAX_STREAM_COUNT == 0x1000_0000_0000_0000u64,
{
    assert(1u64 << 60u64 == 0x1000_0000_0000_0000u64) by (bit_vector);
}

} // verus!
