//! Input fragments and the observations a passive stream monitor may make.
use vstd::prelude::*;
use crate::protocol::ghost_log_core::{Entry, LogProtocol};
use crate::protocol::ghost_log_local::LocalInv;

verus! {

pub type Bytes = Seq<u8>;
pub type Piece = (int, Bytes);
pub struct Tcp {
    pub pos: int,
    pub seq: Option<u32>,
    pub lost: bool,
    pub observed: Set<Piece>,
}
pub struct Tls {
    pub a: Bytes,
    pub b: Bytes,
    pub active: Option<bool>,
    pub at: int,
    pub waiting: bool,
    pub halted: bool,
}
pub type Memory = spec_fn(int) -> Option<u8>;
pub struct Crypto {
    pub seen: Memory,
    pub prefix: Bytes,
}
pub enum State { Host, Tcp(Tcp), Tls(Tls), Crypto(Crypto) }
pub enum Kind { Tcp(Option<u32>), Tls, Crypto }
pub enum Status { Normal, Stop, Malformed, Io }
pub enum Msg {
    Segment(u32, Bytes), Handshake(bool, Bytes), Fragment(int, Bytes),
    Chunks(Seq<Bytes>), Dispatch(bool, u8, Bytes), End(Status), Forward(Bytes, bool),
}
pub struct Act { pub input: Option<Msg>, pub output: Option<Msg> }

pub open spec fn start(k: Kind) -> State {
    match k {
        Kind::Tcp(seq) => State::Tcp(Tcp { pos: 0, seq, lost: false, observed: Set::empty() }),
        Kind::Tls => State::Tls(Tls { a: seq![], b: seq![], active: None, at: 0, waiting: false, halted: false }),
        Kind::Crypto => State::Crypto(Crypto { seen: |i: int| None, prefix: seq![] }),
    }
}

pub open spec fn input(m: Msg) -> bool {
    m is Segment || m is Handshake || m is Fragment
}

pub open spec fn delta(seq: u32, base: u32) -> int {
    let d = seq as int - base as int;
    if d >= 2147483648 { d - 4294967296 }
    else if d < -2147483648 { d + 4294967296 } else { d }
}

pub open spec fn shifted(base: Option<u32>, n: int) -> Option<u32> {
    match base { Some(v) => Some(((v as int + n) % 4294967296) as u32), None => None }
}

pub open spec fn observe(t: Tcp, seq: u32, bytes: Bytes) -> Set<Piece> {
    match t.seq {
        None => t.observed,
        Some(base) => t.observed.insert((t.pos + delta(seq, base), bytes)),
    }
}

/// Every byte was observed at its own stream offset. A capture may contain
/// conflicting retransmissions, and a held segment may be extended by the tail
/// of a longer copy, so the bytes of one chunk may come from several pieces.
pub open spec fn seen_at(obs: Set<Piece>, at: int, b: u8) -> bool {
    exists|p: Piece| #[trigger] obs.contains(p) && p.0 <= at < p.0 + p.1.len() && p.1[at - p.0] == b
}
pub open spec fn sourced(obs: Set<Piece>, at: int, x: Bytes) -> bool {
    forall|i: int| 0 <= i < x.len() ==> seen_at(obs, at + i, #[trigger] x[i])
}

/// The length of the chunks. Each starts immediately after its predecessor.
pub open spec fn span(xs: Seq<Bytes>) -> int
    decreases xs.len(),
{
    if xs.len() == 0 { 0 } else { span(xs.drop_last()) + xs.last().len() }
}

pub open spec fn contiguous(pos: int, xs: Seq<Bytes>, obs: Set<Piece>) -> bool
    decreases xs.len(),
{
    if xs.len() == 0 { true } else {
        let at = pos + span(xs.drop_last());
        &&& contiguous(pos, xs.drop_last(), obs)
        &&& xs.last().len() > 0
        &&& sourced(obs, at, xs.last())
    }
}

pub open spec fn tcp_step(t: Tcp, u: Tcp, seq: u32, bytes: Bytes, xs: Seq<Bytes>) -> bool {
    &&& u.observed == observe(t, seq, bytes)
    &&& contiguous(t.pos, xs, u.observed)
    &&& u.pos == t.pos + span(xs)
    &&& u.seq == shifted(t.seq, span(xs))
    &&& t.lost ==> u.lost
    &&& u.lost || t.seq is None ==> xs.len() == 0
}

/// TLS handshake framing. Length excludes the type and uint24.
pub open spec fn size(b: Bytes) -> int {
    4 + b[1] as int * 65536 + b[2] as int * 256 + b[3] as int
}
pub open spec fn complete(b: Bytes) -> bool { b.len() >= 4 && size(b) <= b.len() }
pub open spec fn buf(t: Tls, side: bool) -> Bytes { if side { t.b } else { t.a } }
pub open spec fn put(t: Tls, side: bool, b: Bytes) -> Tls {
    if side { Tls { b, ..t } } else { Tls { a: b, ..t } }
}
pub open spec fn idle(t: Tls, halt: bool) -> Tls {
    Tls { active: None, at: 0, waiting: false, halted: halt, ..t }
}

pub open spec fn tls_step(t: Tls, u: Tls, e: Act) -> bool {
    &&& !t.halted
    &&& match (t.active, e.input, e.output) {
        (None, Some(Msg::Handshake(d, b)), None) =>
            u == Tls { active: Some(d), ..put(t, d, buf(t,d) + b) },
        (Some(d), None, Some(Msg::Dispatch(side, ty, body))) => {
            let b = buf(t,d).skip(t.at);
            &&& !t.waiting && side == d && complete(b)
            &&& ty == b[0] && body == b.subrange(4, size(b))
            &&& u == Tls { at: t.at + size(b), waiting: true, ..t }
        },
        (Some(_), None, None) => t.waiting && u == Tls { waiting: false, ..t },
        (Some(d), None, Some(Msg::End(r))) => match r {
            Status::Normal => !t.waiting && !complete(buf(t,d).skip(t.at))
                && u == idle(put(t, d, buf(t,d).skip(t.at)), false),
            Status::Stop => t.waiting && u == idle(put(t,d,seq![]), true),
            Status::Malformed => t.waiting && u == idle(Tls { a: seq![], b: seq![], ..t }, true),
            Status::Io => t.waiting && u == idle(t, true),
        },
        _ => false,
    }
}

/// Earliest input wins at every offset, including conflicting overlaps.
pub open spec fn overlay(m: Memory, off: int, data: Bytes) -> Memory {
    |i: int| if m(i) is None && off <= i < off + data.len() { Some(data[i-off]) } else { m(i) }
}
pub open spec fn agrees(b: Bytes, m: Memory) -> bool {
    forall|i: int| 0 <= i < b.len() ==> #[trigger] m(i) == Some(b[i])
}
pub open spec fn header(n: int) -> Bytes {
    seq![0x16u8, 3u8, 3u8, (n / 256) as u8, (n % 256) as u8]
}
pub open spec fn wire(b: Bytes) -> Bytes {
    if b.len() < 4 || size(b) > 16640 { seq![] }
    else { header(size(b)) + b.take(if b.len() < size(b) { b.len() as int } else { size(b) }) }
}
pub open spec fn violation(b: Bytes) -> bool {
    b.len() >= 4 && (size(b) > 16640 || b.len() > size(b))
}
pub open spec fn crypto_step(q: Crypto, r: Crypto, off: int, data: Bytes, out: Bytes, ok: bool) -> bool {
    &&& 0 <= off
    &&& r.seen == overlay(q.seen, off, data)
    &&& q.prefix.is_prefix_of(r.prefix)
    &&& agrees(r.prefix, r.seen)
    &&& wire(r.prefix) == wire(q.prefix) + out
    &&& ok == (r.prefix.len() == q.prefix.len() || !violation(r.prefix))
    &&& ok && data.len() > 0 && off + data.len() > q.prefix.len() ==> (r.seen)(r.prefix.len() as int) is None
}

pub open spec fn action(s: State, e: Act, t: State) -> bool {
    match (s, t) {
        (State::Host, State::Host) => e.input is None && e.output is Some && input(e.output.unwrap()),
        (State::Tcp(x), State::Tcp(y)) => match (e.input, e.output) {
            (Some(Msg::Segment(n, b)), Some(Msg::Chunks(xs))) => tcp_step(x, y, n, b, xs),
            _ => false,
        },
        (State::Tls(x), State::Tls(y)) => tls_step(x, y, e),
        (State::Crypto(x), State::Crypto(y)) => match (e.input, e.output) {
            (Some(Msg::Fragment(o,b)), Some(Msg::Forward(z,ok))) => crypto_step(x,y,o,b,z,ok),
            _ => false,
        },
        _ => false,
    }
}

pub open spec fn init(s: State) -> bool { s is Host || exists|k: Kind| s == #[trigger] start(k) }
pub open spec fn next(s: State, t: State) -> bool { exists|e: Act| #[trigger] action(s,e,t) }
pub open spec fn burst(m: Option<Msg>) -> Seq<Msg> {
    match m { Some(x) => seq![x], None => seq![] }
}

pub struct P;
impl LogProtocol for P {
    type State = State;
    type Field = ();
    type Value = State;
    type Label = Act;
    type Msg = Msg;
    type Consts = int;
    type Mark = ();
    open spec fn mark_expose(_: ()) -> bool { false }
    open spec fn init() -> State { State::Host }
    open spec fn apply(s: State, f: (), v: State) -> State { v }
    open spec fn enabled(s: State, e: Entry<P>) -> bool {
        match e { Entry::Recv(src,m) => src == 0 && input(m), _ => true }
    }
    open spec fn action_holds(e: Act, s: State, t: State, i: int, sent: Seq<Msg>) -> bool {
        &&& (if s is Host { i == 0 } else { i == 1 })
        &&& action(s,e,t)
        &&& sent == burst(e.output)
    }
    open spec fn init_ok(s: State, i: int) -> bool { init(s) }
    open spec fn next(s: State, t: State, i: int) -> bool { next(s,t) }
    proof fn lemma_init_ok(i: int) {}
    proof fn lemma_action_next(e: Act, s: State, t: State, i: int, sent: Seq<Msg>) {}
}
impl LocalInv for P {
    open spec fn label_compatible(e: Act, trigger: Option<Entry<P>>) -> bool {
        trigger == Some(match e.input { Some(m) => Entry::<P>::Recv(0,m), None => Entry::<P>::Tick })
    }
    open spec fn dst_ok(e: Act, trigger: Option<Entry<P>>, dst: int) -> bool {
        dst == if e.output is Some && input(e.output.unwrap()) { 1int } else { 0int }
    }
}
} // verus!
