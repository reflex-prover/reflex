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
pub struct Dns {
    pub client: DnsSide,
    pub server: DnsSide,
}
/// One side of a DNS stream: all its bytes so far, and those that the parser has.
pub struct DnsSide { pub known: bool, pub all: Bytes, pub given: Bytes }
/// What a flow asks of its parsers. Each connection has its own number.
pub enum Call { Open(int, bool), End(int), Data(int, bool, Bytes) }
/// One side of a connection. `whole`: its stream is read from the start.
pub struct Half { pub first: Option<u32>, pub whole: bool, pub tcp: Tcp }
pub struct Live { pub id: int, pub orig_a: bool, pub closing: bool, pub orig: Half, pub resp: Half }
/// All connections between one pair of ports, one after the other.
pub struct Flow {
    pub next: int,
    pub live: Option<Live>,
    pub calls: Seq<Call>,
}
/// A TCP packet of a flow. The caller chooses the last four: whether the ports show that the
/// server sent it, whether the packet before came shortly before, whether a parser reads the
/// connection, and whether the budget of all connections ends the streams that wait.
pub struct Pkt {
    pub from_a: bool, pub syn: bool, pub ack: bool, pub fin: bool, pub rst: bool, pub seq: u32, pub data: Bytes,
    pub flip: bool, pub recent: bool, pub wanted: bool, pub cut: bool,
}
/// An IKE_SA_INIT message: how many proposals and which key exchange methods it has, the method and
/// size of its key, and the rest of it. A packet can be cut off: `offers` and `complete` say that the
/// capture has all proposals and the whole message, `length` is its size and `seen` what the capture has.
pub struct Note {
    pub proposals: usize, pub methods: Seq<u16>, pub others: u64, pub share: Option<(u16, usize)>, pub data: Bytes,
    pub offers: bool, pub complete: bool, pub length: u32, pub seen: usize,
}
/// A record in the log: the response that accepted, the request that it answers, and the last request.
/// If each request that is held was refused, the record has the offers of the last one.
pub struct Record { pub request: Option<Note>, pub last: Option<Note>, pub response: Note }
/// All messages of one IKEv2 negotiation in the order of the capture, and its records.
pub struct Ike { pub requests: Seq<Note>, pub responses: Seq<Note>, pub written: Seq<Record> }
pub enum State { Host, Tcp(Tcp), Tls(Tls), Crypto(Crypto), Dns(Dns), Flow(Flow), Ike(Ike) }
pub enum Kind { Tcp(Option<u32>), Tls, Crypto, Dns, Flow, Ike }
pub enum Status { Normal, Stop, Malformed, Io }
pub enum Msg {
    Segment(u32, Bytes), Handshake(bool, Bytes), Fragment(int, Bytes),
    DnsChunk(bool, bool, Bytes), Packet(Pkt), Expire, Note(bool, Note), Finish,
    Fed(Bytes), Calls(Seq<Call>), Logged(Option<Record>),
    Chunks(Seq<Bytes>), Dispatch(bool, u8, Bytes), End(Status), Forward(Bytes, bool),
}
pub struct Act { pub input: Option<Msg>, pub output: Option<Msg> }

pub open spec fn start(k: Kind) -> State {
    match k {
        Kind::Tcp(seq) => State::Tcp(Tcp { pos: 0, seq, lost: false, observed: Set::empty() }),
        Kind::Tls => State::Tls(Tls { a: seq![], b: seq![], active: None, at: 0, waiting: false, halted: false }),
        Kind::Crypto => State::Crypto(Crypto { seen: |i: int| None, prefix: seq![] }),
        Kind::Dns => State::Dns(Dns { client: unread(), server: unread() }),
        Kind::Flow => State::Flow(Flow { next: 0, live: None, calls: seq![] }),
        Kind::Ike => State::Ike(Ike { requests: seq![], responses: seq![], written: seq![] }),
    }
}
pub open spec fn unread() -> DnsSide { DnsSide { known: false, all: seq![], given: seq![] } }

pub open spec fn input(m: Msg) -> bool {
    m is Segment || m is Handshake || m is Fragment || m is DnsChunk || m is Packet || m is Expire || m is Note || m is Finish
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

/// The first bytes of a DNS message in TCP: a length of at least a header, the direction bit,
/// a known opcode, no reserved bit and at most one question.
pub open spec fn dns_byte(h: Bytes, i: int, client: bool) -> bool {
    if i == 1 { h[0] as int * 256 + h[1] as int >= 12 }
    else if i == 4 { (h[4] < 128) == client && (h[4] as int / 8) % 16 <= 6 }
    else if i == 5 { (h[5] as int / 64) % 2 == 0 }
    else if i == 6 { h[6] == 0 }
    else if i == 7 { h[7] <= 1 }
    else { true }
}
pub open spec fn dns_fits(h: Bytes, client: bool) -> bool {
    forall|i: int| 0 <= i < h.len() && i < 8 ==> #[trigger] dns_byte(h, i, client)
}
/// What the parser is to have of a side: all of it from the first captured byte, or nothing.
pub open spec fn dns_due(known: bool, all: Bytes, client: bool) -> Bytes {
    if known || (all.len() >= 8 && dns_fits(all, client)) { all } else { seq![] }
}
pub open spec fn dns_side(d: Dns, client: bool) -> DnsSide { if client { d.client } else { d.server } }
pub open spec fn dns_step(d: Dns, e: Dns, known: bool, client: bool, b: Bytes, out: Bytes) -> bool {
    let (x, y) = (dns_side(d, client), dns_side(e, client));
    &&& dns_side(e, !client) == dns_side(d, !client)
    &&& b.len() > 0
    &&& x.all.len() > 0 ==> known == x.known
    &&& y.known == known && y.all == x.all + b
    &&& y.given == x.given + out
    &&& y.given == dns_due(known, y.all, client)
}

pub open spec fn half(l: Live, orig: bool) -> Half { if orig { l.orig } else { l.resp } }
pub open spec fn unseen() -> Half {
    Half { first: None, whole: true, tcp: Tcp { pos: 0, seq: None, lost: false, observed: Set::empty() } }
}
pub open spec fn past_syn(seq: u32) -> u32 { ((seq as int + 1) % 4294967296) as u32 }
pub open spec fn data_at(p: Pkt) -> u32 { if p.syn { past_syn(p.seq) } else { p.seq } }
/// A SYN that repeats the first number of its side belongs to the connection, unless that ended.
/// Another one does only if its side is new and no parser has bytes of the connection.
pub open spec fn may_replace(l: Live, p: Pkt, replace: bool) -> bool {
    let first = half(l, p.from_a == l.orig_a).first;
    if p.syn && !p.ack {
        &&& l.closing ==> replace
        &&& !l.closing && first == Some(past_syn(p.seq)) ==> !replace
        &&& !replace ==> first == Some(past_syn(p.seq)) || (first is None && l.orig.tcp.pos == 0 && l.resp.tcp.pos == 0)
    } else { !replace }
}
/// The client is the sender, unless the packet or the ports show a server.
pub open spec fn client_a(p: Pkt) -> bool {
    if (p.syn && p.ack) || (!p.syn && p.flip) { !p.from_a } else { p.from_a }
}
pub open spec fn lose(t: Tcp) -> Tcp { Tcp { lost: true, ..t } }
pub open spec fn may_lose(t: Tcp, u: Tcp) -> bool { u == t || u == lose(t) }
/// The stream of a side starts at the number of its first packet.
pub open spec fn based(t: Tcp, first: Option<u32>) -> Tcp { if t.seq is None { Tcp { seq: first, ..t } } else { t } }
pub open spec fn read(t: Tcp, u: Tcp, p: Pkt, xs: Seq<Bytes>) -> bool {
    ||| xs.len() == 0 && may_lose(t, u)
    ||| p.data.len() > 0 && p.wanted && exists|z: Tcp| #[trigger] tcp_step(t, z, data_at(p), p.data, xs) && may_lose(z, u)
}
pub open spec fn takes(l: Live, m: Live, p: Pkt, xs: Seq<Bytes>) -> bool {
    let orig = p.from_a == l.orig_a;
    let (x, y) = (half(l, orig), half(m, orig));
    let (o, q) = (half(l, !orig), half(m, !orig));
    &&& m.id == l.id && m.orig_a == l.orig_a
    &&& l.closing || p.rst ==> m.closing
    &&& m.closing ==> l.closing || p.rst || p.fin
    &&& y.first == if x.first is Some { x.first } else { Some(data_at(p)) }
    &&& x.first is Some ==> y.whole == x.whole
    &&& read(based(x.tcp, y.first), y.tcp, p, xs)
    &&& q.first == o.first && may_lose(o.tcp, q.tcp)
    &&& o.first is Some ==> q.whole == o.whole
}
pub open spec fn data_calls(id: int, orig: bool, xs: Seq<Bytes>) -> Seq<Call> {
    Seq::new(xs.len(), |i: int| Call::Data(id, orig, xs[i]))
}
pub open spec fn ends(f: Flow, replace: bool) -> Seq<Call> {
    if replace { seq![Call::End(f.live.unwrap().id)] } else { seq![] }
}
/// The connection that takes the packet: the live one, or a new one.
pub open spec fn holder(f: Flow, p: Pkt, replace: bool) -> Live {
    if f.live is Some && !replace { f.live.unwrap() }
    else { Live { id: f.next, orig_a: client_a(p), closing: false, orig: unseen(), resp: unseen() } }
}
pub open spec fn packet_step(f: Flow, g: Flow, p: Pkt, out: Seq<Call>, replace: bool, xs: Seq<Bytes>) -> bool {
    let fresh = f.live is None || replace;
    let l = holder(f, p, replace);
    &&& if f.live is Some { may_replace(f.live.unwrap(), p, replace) } else { !replace }
    &&& if f.live is None && !p.syn && p.data.len() == 0 { g.live is None && g.next == f.next && out == Seq::<Call>::empty() }
        else {
            &&& g.next == if fresh { f.next + 1 } else { f.next }
            &&& g.live is Some && takes(l, g.live.unwrap(), p, xs)
            &&& out == ends(f, replace) + (if fresh { seq![Call::Open(l.id, l.orig_a)] } else { seq![] })
                + data_calls(l.id, p.from_a == l.orig_a, xs)
        }
}
pub open spec fn flow_step(f: Flow, g: Flow, m: Msg, out: Seq<Call>) -> bool {
    &&& g.calls == f.calls + out
    &&& match m {
        Msg::Packet(p) => exists|replace: bool, xs: Seq<Bytes>| #[trigger] packet_step(f, g, p, out, replace, xs),
        Msg::Expire => g.live is None && g.next == f.next && out == ends(f, f.live is Some),
        _ => false,
    }
}

/// A response accepts if it has one proposal with one key exchange method. Otherwise it is a refusal.
pub open spec fn accepts(m: Note) -> bool { m.proposals == 1 && m.methods.len() == 1 }
/// Nothing that the capture has of the two shows that they are different messages.
pub open spec fn copies(a: Note, b: Note) -> bool {
    &&& a.length == b.length
    &&& a.share is None || b.share is None || a.share == b.share
    &&& a.offers && b.offers ==> a.methods == b.methods && a.others == b.others
}
/// A copy of a response, of which the capture has more.
pub open spec fn improves(held: Note, m: Note) -> bool { accepts(m) && m.seen > held.seen && copies(m, held) }
/// The first response that accepts, or the best copy of it so far.
pub open spec fn accepted(xs: Seq<Note>) -> Option<Note>
    decreases xs.len(),
{
    if xs.len() == 0 { None } else {
        let m = xs.last();
        match accepted(xs.drop_last()) {
            Some(x) => if improves(x, m) { Some(m) } else { Some(x) },
            None => if accepts(m) { Some(m) } else { None },
        }
    }
}
/// Where a copy of this request is among those held, or their number if there is none.
pub open spec fn place(h: Seq<Note>, m: Note) -> int
    decreases h.len(),
{ if h.len() == 0 { 0 } else if copies(m, h[0]) { 0 } else { 1 + place(h.drop_first(), m) } }
/// How many different requests are held.
pub open spec fn cap() -> nat { 8 }
/// A copy only takes the place of one that was cut off more. Another request comes last.
pub open spec fn keep(h: Seq<Note>, m: Note) -> Seq<Note> {
    let at = place(h, m);
    if 0 <= at < h.len() { if m.seen > h[at].seen { h.update(at, m) } else { h } }
    else if h.len() >= cap() { h.remove(0).push(m) } else { h.push(m) }
}
/// The different requests, in the order in which they came, each in its best copy.
pub open spec fn held(xs: Seq<Note>) -> Seq<Note>
    decreases xs.len(),
{ if xs.len() == 0 { seq![] } else { keep(held(xs.drop_last()), xs.last()) } }
/// Whether the request has a key for the method that the response takes.
pub open spec fn has_key(m: Note, response: Note) -> bool {
    m.share matches Some(s) && response.methods.len() > 0 && response.methods[0] == s.0
}
/// The last request with such a key, or the last one without a key.
pub open spec fn last_that(h: Seq<Note>, response: Option<Note>) -> Option<Note>
    decreases h.len(),
{
    if h.len() == 0 { None }
    else if match response { Some(x) => has_key(h.last(), x), None => h.last().share is None } { Some(h.last()) }
    else { last_that(h.drop_last(), response) }
}
/// The request that the response answers. The others were refused.
pub open spec fn answered(h: Seq<Note>, response: Note) -> Option<Note> {
    match last_that(h, Some(response)) { Some(m) => Some(m), None => last_that(h, None) }
}
/// Both messages are whole and belong together, so nothing better can come.
pub open spec fn ready(h: Seq<Note>, response: Note) -> bool {
    response.complete && (answered(h, response) matches Some(m) && m.complete)
}
pub open spec fn record(h: Seq<Note>, response: Note) -> Record {
    Record { request: answered(h, response), last: if h.len() > 0 { Some(h.last()) } else { None }, response }
}
/// Whether `x` is the message that waits after it came.
pub open spec fn taken(held: Option<Note>, x: Note) -> bool {
    match held { None => accepts(x), Some(h) => improves(h, x) }
}
/// The response that has no record yet.
pub open spec fn waiting(q: Ike) -> Option<Note> { if q.written.len() == 0 { accepted(q.responses) } else { None } }
pub open spec fn gained(r: Option<Record>) -> Seq<Record> { match r { Some(x) => seq![x], None => seq![] } }
/// A waiting response is written once it and the request that it answers are whole, and at the latest when the wait ends.
pub open spec fn ike_step(q: Ike, r: Ike, m: Msg, out: Option<Record>) -> bool {
    let seen = match m {
        Msg::Note(true, x) => Ike { responses: q.responses.push(x), ..q },
        Msg::Note(false, x) => Ike { requests: q.requests.push(x), ..q },
        _ => q,
    };
    let h = held(seen.requests);
    &&& m is Note || m is Finish
    &&& out == match waiting(seen) {
            Some(x) if m is Finish || (ready(h, x) && (m->Note_0 ==> taken(waiting(q), m->Note_1))) => Some(record(h, x)),
            _ => None,
        }
    &&& r == Ike { written: q.written + gained(out), ..seen }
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
        (State::Dns(x), State::Dns(y)) => match (e.input, e.output) {
            (Some(Msg::DnsChunk(known,client,b)), Some(Msg::Fed(z))) => dns_step(x,y,known,client,b,z),
            _ => false,
        },
        (State::Flow(x), State::Flow(y)) => match (e.input, e.output) {
            (Some(m), Some(Msg::Calls(z))) => flow_step(x,y,m,z),
            _ => false,
        },
        (State::Ike(x), State::Ike(y)) => match (e.input, e.output) {
            (Some(m), Some(Msg::Logged(z))) => ike_step(x,y,m,z),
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
