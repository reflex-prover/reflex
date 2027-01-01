//! PQSee capture/tcp.rs, the connections between one pair of ports, Apache-2.0. See port-audit.md.
use super::connection::{Connection, Header, Opens, repeats, joins, started};
use super::tcp::{Endpoint, chunk_views};
use std::collections::BTreeMap;
use vstd::prelude::*;
use crate::protocol::Pqsee::model::*;

verus! {

/// A TCP packet, and what the caller finds out about it. `likely_server`: the ports show that
/// the server sent it. `recent`: the packet before came at most a second earlier. `wanted`,
/// `still_wanted`: a parser reads the connection, before and after this packet. `over_budget`:
/// the connections hold too many bytes, so this one gives up the streams that wait.
pub struct Segment<'a> {
    pub from_a: bool,
    pub syn: bool,
    pub ack: bool,
    pub fin: bool,
    pub rst: bool,
    pub seq: u32,
    pub payload: &'a [u8],
    pub likely_server: bool,
    pub recent: bool,
    pub wanted: bool,
    pub still_wanted: bool,
    pub over_budget: bool,
}
impl<'a> Segment<'a> {
    pub open spec fn view(self) -> Pkt {
        Pkt { from_a: self.from_a, syn: self.syn, ack: self.ack, fin: self.fin, rst: self.rst, seq: self.seq, data: self.payload@,
            flip: self.likely_server, recent: self.recent, wanted: self.wanted, cut: self.over_budget }
    }
}

/// What the parsers are asked to do. `Table::packet` calls them instead.
pub enum Event { Open(u64, bool), End(u64), Data(u64, bool, Vec<u8>) }
pub open spec fn event(e: Event) -> Call {
    match e {
        Event::Open(id, orig_a) => Call::Open(id as int, orig_a),
        Event::End(id) => Call::End(id as int),
        Event::Data(id, orig, b) => Call::Data(id as int, orig, b@),
    }
}
pub open spec fn events(v: Seq<Event>) -> Seq<Call> { v.map_values(|e: Event| event(e)) }

pub struct Conn { pub id: u64, pub orig_a: bool, pub orig: Endpoint, pub resp: Endpoint, pub facts: Connection }
pub struct Table { pub conn: Option<Conn>, pub created: u64, pub extended: bool }

/// The code of one side matches its spec state.
pub open spec fn side_ok(e: Endpoint, first: Option<u32>, whole: bool, h: Half) -> bool {
    &&& e.well(h.tcp.observed) && e.view_at(h.tcp.observed) == h.tcp
    &&& h.first == first && (first is Some ==> h.whole == whole)
    &&& first is None <==> e.next_seq is None
    &&& first is None ==> e.size == 0
    &&& e.next > 0 ==> e.size > 0
}
impl Conn {
    pub open spec fn well(self, l: Live) -> bool {
        &&& l.id == self.id && l.orig_a == self.orig_a && l.closing == self.facts.closing
        &&& self.facts.wf()
        &&& side_ok(self.orig, self.facts.orig.first, self.facts.whole(true), l.orig)
        &&& side_ok(self.resp, self.facts.resp.first, self.facts.whole(false), l.resp)
    }
    /// Offsets stay far below 2^63.
    pub open spec fn bounded(self) -> bool {
        self.orig.next <= 0x7fff_fffe_0000_0000int && self.resp.next <= 0x7fff_fffe_0000_0000int
    }
}
impl Table {
    pub open spec fn well(self, f: Flow) -> bool {
        &&& self.created == f.next
        &&& (self.conn is None <==> f.live is None)
        &&& self.conn matches Some(c) ==> c.well(f.live.unwrap())
    }
    pub open spec fn bounded(self) -> bool {
        self.created < u64::MAX && (self.conn matches Some(c) ==> c.bounded())
    }
}

/// `endpoint.pending.clear(); endpoint.pending_bytes = 0;`
fn forget(e: &mut Endpoint, Ghost(obs): Ghost<Set<Piece>>)
    requires old(e).well(obs),
    ensures e.well(obs), e.view_at(obs) == old(e).view_at(obs), e.size == old(e).size, e.pending_bytes == 0,
{
    e.pending.clear();
    e.pending_bytes = 0;
    proof { assert(e.pending@.dom().len() == 0); }
}

/// `if self.conns.settle(..)`: a side that waits for a gap is lost.
fn give_up(e: &mut Endpoint, Ghost(obs): Ghost<Set<Piece>>)
    requires old(e).well(obs),
    ensures e.well(obs), may_lose(old(e).view_at(obs), e.view_at(obs)), e.size == old(e).size,
{
    if e.pending_bytes > 0 {
        e.lost = true;
        forget(e, Ghost(obs));
    }
}

/// `conn.facts.observe(header)`, with its contract written out for the two sides.
fn observe_flags(facts: &mut Connection, h: Header)
    requires old(facts).wf(), old(facts).takes(h),
    ensures facts.wf(),
        old(facts).orig.first is Some ==> facts.whole(true) == old(facts).whole(true),
        old(facts).resp.first is Some ==> facts.whole(false) == old(facts).whole(false),
        facts.side(!h.from_orig) == old(facts).side(!h.from_orig),
        started(old(facts).side(h.from_orig), facts.side(h.from_orig), h),
        facts.closing == (old(facts).closing || h.rst || (h.fin && facts.orig.fin && facts.resp.fin)),
{
    facts.observe(h);
    proof {
        assert(old(facts).side(true) == old(facts).orig);
        assert(old(facts).side(false) == old(facts).resp);
    }
}

/// The end of `Table::packet` for one side: no parser reads it, or the budget is used up.
fn settle(e: &mut Endpoint, unread: bool, over_budget: bool, Ghost(obs): Ghost<Set<Piece>>)
    requires old(e).well(obs),
    ensures e.well(obs), may_lose(old(e).view_at(obs), e.view_at(obs)), e.size == old(e).size,
        e.next == old(e).next, e.next_seq == old(e).next_seq,
{
    if unread { forget(e, Ghost(obs)); }
    if over_budget { give_up(e, Ghost(obs)); }
}

/// Both sides after a packet make up the connection's next state.
proof fn assembled(l: Live, m: Live, facts: Connection, was: Connection, p: Pkt, xs: Seq<Bytes>, h: Header)
    requires
        h == (Header { from_orig: p.from_a == l.orig_a, syn: p.syn, ack: p.ack, fin: p.fin, rst: p.rst, seq: p.seq }),
        m.id == l.id, m.orig_a == l.orig_a, l.closing == was.closing, m.closing == facts.closing,
        facts.closing == (was.closing || h.rst || (h.fin && facts.orig.fin && facts.resp.fin)),
        half(l, h.from_orig).first == was.side(h.from_orig).first,
        half(m, h.from_orig).first == facts.side(h.from_orig).first,
        started(was.side(h.from_orig), facts.side(h.from_orig), h),
        half(l, h.from_orig).first is Some ==> half(m, h.from_orig).whole == half(l, h.from_orig).whole,
        half(l, !h.from_orig).first is Some ==> half(m, !h.from_orig).whole == half(l, !h.from_orig).whole,
        half(m, !h.from_orig).first == half(l, !h.from_orig).first,
        read(based(half(l, h.from_orig).tcp, half(m, h.from_orig).first), half(m, h.from_orig).tcp, p, xs),
        may_lose(half(l, !h.from_orig).tcp, half(m, !h.from_orig).tcp),
    ensures takes(l, m, p, xs),
{
    hide(read);
}

proof fn pushed(v: Seq<Event>, e: Event)
    ensures events(v.push(e)) == events(v).push(event(e)),
{ assert(events(v.push(e)) =~= events(v).push(event(e))); }

proof fn stepped(f: Flow, g: Flow, p: Pkt, out: Seq<Call>, replace: bool, xs: Seq<Bytes>)
    requires packet_step(f, g, p, out, replace, xs), g.calls == f.calls + out,
    ensures flow_step(f, g, Msg::Packet(p), out),
{
    let m = Msg::Packet(p);
    assert(m is Packet && m->Packet_0 == p);
    assert(exists|r: bool, ys: Seq<Bytes>| #[trigger] packet_step(f, g, p, out, r, ys));
}

proof fn loses(t: Tcp, u: Tcp, v: Tcp, p: Pkt, xs: Seq<Bytes>)
    requires read(t, u, p, xs), may_lose(u, v),
    ensures read(t, v, p, xs),
{
    if !(xs.len() == 0 && may_lose(t, u)) {
        let z = choose|z: Tcp| #[trigger] tcp_step(t, z, data_at(p), p.data, xs) && may_lose(z, u);
        assert(tcp_step(t, z, data_at(p), p.data, xs) && may_lose(z, v));
    }
}

/// The part of `Table::packet` that takes the payload into the stream of its side.
fn payload(endpoint: &mut Endpoint, first: Option<u32>, ignored: bool, seg: &Segment, Ghost(x): Ghost<Half>) -> (r: (Vec<Vec<u8>>, Ghost<Tcp>))
    requires side_ok(*old(endpoint), x.first, x.whole, x), old(endpoint).next <= 0x7fff_fffe_0000_0000int,
        seg.payload@.len() <= 0x7fff_ffff, first is Some, x.first is Some ==> x.first == first,
    ensures endpoint.well(r.1@.observed), endpoint.view_at(r.1@.observed) == r.1@,
        read(based(x.tcp, first), r.1@, seg@, chunk_views(r.0@)),
        endpoint.next_seq is Some, endpoint.next > 0 ==> endpoint.size > 0,
{
    let ghost p = seg@;
    let ghost obs = x.tcp.observed;
    let ghost t = based(x.tcp, first);
    if endpoint.next_seq.is_none() {
        endpoint.next_seq = first;
    }
    assert(endpoint.well(obs) && endpoint.view_at(obs) == t);
    // Without extended mode, a partial connection is not parsed, so it holds nothing back.
    if seg.payload.len() > 0 && seg.wanted && !ignored {
        let seq = if seg.syn { seg.seq.wrapping_add(1) } else { seg.seq };
        let chunks = endpoint.accept(seq, seg.payload, Ghost(obs));
        let ghost z = endpoint.view_at(observe(t, seq, seg.payload@));
        proof {
            assert(seq == data_at(p));
            assert(tcp_step(t, z, data_at(p), p.data, chunk_views(chunks@)) && may_lose(z, z));
        }
        return (chunks, Ghost(z));
    } else if seg.payload.len() > 0 {
        if let Some(next_seq) = endpoint.next_seq {
            let wrapped = seg.seq.wrapping_sub(next_seq);
            #[verifier::truncate]
            let signed = wrapped as i32;
            let end = endpoint.next as i64 + signed as i64 + seg.payload.len() as i64;
            let end = if end > 0 { end as u64 } else { 0 };
            if end > endpoint.size { endpoint.size = end; }
        }
    }
    let chunks: Vec<Vec<u8>> = Vec::new();
    proof { assert(chunk_views(chunks@) =~= seq![]); }
    (chunks, Ghost(t))
}

pub open spec fn endpoint_of(c: Conn, orig: bool) -> Endpoint { if orig { c.orig } else { c.resp } }

/// The coupling of a connection, for the sender's side and the other one.
proof fn parts(c: Conn, l: Live, orig: bool)
    requires c.well(l), c.bounded(),
    ensures c.facts.wf(), l.id == c.id, l.orig_a == c.orig_a, l.closing == c.facts.closing,
        side_ok(endpoint_of(c, orig), half(l, orig).first, half(l, orig).whole, half(l, orig)),
        side_ok(endpoint_of(c, !orig), half(l, !orig).first, half(l, !orig).whole, half(l, !orig)),
        endpoint_of(c, orig).next <= 0x7fff_fffe_0000_0000int,
        endpoint_of(c, !orig).well(half(l, !orig).tcp.observed),
        c.facts.side(orig).first == half(l, orig).first, c.facts.side(!orig).first == half(l, !orig).first,
{}

/// The sides after a packet make up the connection again, and its next state.
proof fn joined(c: Conn, l: Live, m: Live, d: Conn, u: Tcp, p: Pkt, xs: Seq<Bytes>, h: Header)
    requires
        h == (Header { from_orig: p.from_a == l.orig_a, syn: p.syn, ack: p.ack, fin: p.fin, rst: p.rst, seq: p.seq }),
        c.well(l), d.facts.wf(), d.id == c.id, d.orig_a == c.orig_a,
        m.id == l.id, m.orig_a == l.orig_a, m.closing == d.facts.closing,
        d.facts.closing == (c.facts.closing || h.rst || (h.fin && d.facts.orig.fin && d.facts.resp.fin)),
        started(c.facts.side(h.from_orig), d.facts.side(h.from_orig), h),
        d.facts.side(!h.from_orig) == c.facts.side(!h.from_orig),
        c.facts.orig.first is Some ==> d.facts.whole(true) == c.facts.whole(true),
        c.facts.resp.first is Some ==> d.facts.whole(false) == c.facts.whole(false),
        ({
            let (x, y) = (half(l, h.from_orig), half(m, h.from_orig));
            let e = endpoint_of(d, h.from_orig);
            &&& y == (Half { first: d.facts.side(h.from_orig).first, whole: d.facts.whole(h.from_orig), tcp: e.view_at(u.observed) })
            &&& e.well(u.observed) && read(based(x.tcp, y.first), u, p, xs) && may_lose(u, y.tcp)
            &&& e.next_seq is Some && (e.next > 0 ==> e.size > 0)
        }),
        ({
            let (o, q) = (half(l, !h.from_orig), half(m, !h.from_orig));
            let (e, was) = (endpoint_of(d, !h.from_orig), endpoint_of(c, !h.from_orig));
            &&& q == (Half { first: o.first, whole: d.facts.whole(!h.from_orig), tcp: e.view_at(o.tcp.observed) })
            &&& e.well(o.tcp.observed) && may_lose(o.tcp, q.tcp)
            &&& e.size == was.size && e.next == was.next && e.next_seq == was.next_seq
        }),
    ensures d.well(m), takes(l, m, p, xs),
{
    hide(read);
    hide(Endpoint::well);
    let orig = h.from_orig;
    let (x, y) = (half(l, orig), half(m, orig));
    loses(based(x.tcp, y.first), u, y.tcp, p, xs);
    assembled(l, m, d.facts, c.facts, p, xs, h);
    assert(side_ok(endpoint_of(d, orig), d.facts.side(orig).first, d.facts.whole(orig), y));
    assert(side_ok(endpoint_of(d, !orig), d.facts.side(!orig).first, d.facts.whole(!orig), half(m, !orig)));
}

impl Conn {
    /// The part of `Table::packet` after the lookup, without the parsers and the timers.
    fn packet(self, extended: bool, seg: &Segment, Ghost(l): Ghost<Live>) -> (r: (Conn, Vec<Vec<u8>>, Ghost<Live>))
        requires self.well(l), self.bounded(), seg.payload@.len() <= 0x7fff_ffff,
            self.facts.takes(Header { from_orig: seg.from_a == self.orig_a, syn: seg.syn, ack: seg.ack, fin: seg.fin, rst: seg.rst, seq: seg.seq }),
        ensures r.0.well(r.2@), takes(l, r.2@, seg@, chunk_views(r.1@)),
    {
        hide(Endpoint::well);
        hide(Conn::well);
        hide(side_ok);
        hide(started);
        hide(Connection::whole);
        hide(Connection::wf);
        hide(read);
        hide(takes);
        let ghost p = seg@;
        let ghost c = self;
        let mut facts = self.facts;
        let is_orig = seg.from_a == self.orig_a;
        proof { parts(c, l, is_orig); }
        let header = Header { from_orig: is_orig, syn: seg.syn, ack: seg.ack, fin: seg.fin, rst: seg.rst, seq: seg.seq };
        observe_flags(&mut facts, header);
        let first = if is_orig { facts.orig.first } else { facts.resp.first };
        proof {
            assert(first == facts.side(is_orig).first);
            assert(first is Some && (half(l, is_orig).first is Some ==> half(l, is_orig).first == first)) by { reveal(started); }
        }
        let ignored = facts.partial && !extended;
        let (id, orig_a) = (self.id, self.orig_a);
        let (mut endpoint, mut other) = if is_orig { (self.orig, self.resp) } else { (self.resp, self.orig) };
        assert(endpoint == endpoint_of(c, is_orig) && other == endpoint_of(c, !is_orig));
        let (chunks, u) = payload(&mut endpoint, first, ignored, seg, Ghost(half(l, is_orig)));
        let ghost seen = u@.observed;
        let ghost held = half(l, !is_orig).tcp.observed;
        let unread = ignored || !seg.still_wanted;
        proof { assert(other.view_at(held) == half(l, !is_orig).tcp) by { reveal(side_ok); } }
        settle(&mut endpoint, unread, seg.over_budget, Ghost(seen));
        settle(&mut other, unread, seg.over_budget, Ghost(held));
        let ghost y = Half { first, whole: facts.whole(is_orig), tcp: endpoint.view_at(seen) };
        let ghost q = Half { first: half(l, !is_orig).first, whole: facts.whole(!is_orig), tcp: other.view_at(held) };
        let ghost m = Live { id: l.id, orig_a: l.orig_a, closing: facts.closing,
            orig: if is_orig { y } else { q }, resp: if is_orig { q } else { y } };
        let ghost (e, o) = (endpoint, other);
        let (orig, resp) = if is_orig { (endpoint, other) } else { (other, endpoint) };
        let conn = Conn { id, orig_a, orig, resp, facts };
        proof {
            assert(endpoint_of(conn, is_orig) == e && endpoint_of(conn, !is_orig) == o);
            assert(half(m, is_orig) == y && half(m, !is_orig) == q);
            joined(c, l, m, conn, u@, p, chunk_views(chunks@), header);
        }
        (conn, chunks, Ghost(m))
    }
}

impl Table {
    pub fn new(extended: bool) -> (r: Self)
        ensures State::Flow(Flow { next: 0, live: None, calls: seq![] }) == start(Kind::Flow),
            r.well(Flow { next: 0, live: None, calls: seq![] }),
    { Self { conn: None, created: 0, extended } }

    /// `remove`: the timeout, a full table, the end of the capture.
    pub(in crate::ports::pqsee) fn expire(&mut self, Ghost(f): Ghost<Flow>) -> (r: (Vec<Event>, Ghost<Flow>))
        requires old(self).well(f),
        ensures self.well(r.1@), flow_step(f, r.1@, Msg::Expire, events(r.0@)),
    {
        let mut calls = Vec::new();
        if let Some(conn) = self.conn.take() {
            calls.push(Event::End(conn.id));
        }
        let ghost g = Flow { live: None, calls: f.calls + events(calls@), ..f };
        proof { assert(events(calls@) =~= ends(f, f.live is Some)); }
        (calls, Ghost(g))
    }

    /// `Table::packet` for one pair of ports.
    pub(in crate::ports::pqsee) fn packet(&mut self, seg: &Segment, Ghost(f): Ghost<Flow>) -> (r: (Vec<Event>, Ghost<Flow>))
        requires old(self).well(f), old(self).bounded(), seg.payload@.len() <= 0x7fff_ffff,
        ensures self.well(r.1@), flow_step(f, r.1@, Msg::Packet(seg@), events(r.0@)),
    {
        let ghost p = seg@;
        let mut calls: Vec<Event> = Vec::new();
        let pure_syn = seg.syn && !seg.ack;
        // A new SYN can start a new connection on the same ports, in either direction.
        let replaced = match &self.conn {
            Some(c) => {
                let from_orig = seg.from_a == c.orig_a;
                let header = Header { from_orig, syn: seg.syn, ack: seg.ack, fin: seg.fin, rst: seg.rst, seq: seg.seq };
                pure_syn && match c.facts.opens(header, c.orig.size > 0, c.resp.size > 0, seg.recent) { Opens::New => true, Opens::Same => false }
            },
            None => false,
        };
        if replaced {
            if let Some(conn) = self.conn.take() {
                calls.push(Event::End(conn.id));
            }
        }
        proof { assert(events(calls@) =~= ends(f, replaced)); }
        let ghost l = holder(f, p, replaced);
        let ghost fresh = f.live is None || replaced;
        if self.conn.is_none() {
            if seg.payload.len() == 0 && !seg.syn {
                let ghost g = Flow { calls: f.calls + events(calls@), ..f };
                proof {
                    assert(events(calls@) =~= Seq::<Call>::empty());
                    stepped(f, g, p, events(calls@), replaced, seq![]);
                }
                return (calls, Ghost(g));
            }
            // Only a server sends a SYN-ACK, whatever its port.
            let syn_ack = seg.syn && !pure_syn;
            let flip = syn_ack || (!pure_syn && seg.likely_server);
            let orig_a = if flip { !seg.from_a } else { seg.from_a };
            let id = self.created;
            self.created += 1;
            let conn = Conn { id, orig_a, orig: Endpoint::new(None), resp: Endpoint::new(None), facts: Connection::new() };
            proof { pushed(calls@, Event::Open(id, orig_a)); }
            calls.push(Event::Open(id, orig_a));
            proof { assert(conn.well(l)); }
            self.conn = Some(conn);
        }
        let ghost head = events(calls@);
        proof {
            assert(head =~= ends(f, replaced) + (if fresh { seq![Call::Open(l.id, l.orig_a)] } else { seq![] }));
        }
        let mut conn = match self.conn.take() { Some(c) => c, None => { proof { assert(false); } return (calls, Ghost(f)); } };
        assert(conn.well(l) && conn.bounded());
        let is_orig = seg.from_a == conn.orig_a;
        let id = conn.id;
        let (conn, chunks, m) = conn.packet(self.extended, seg, Ghost(l));
        let ghost xs = chunk_views(chunks@);
        self.give(&mut calls, id, is_orig, chunks);
        let ghost g = Flow { next: self.created as int, live: Some(m@), calls: f.calls + events(calls@) };
        proof {
            assert(packet_step(f, g, p, events(calls@), replaced, xs));
            stepped(f, g, p, events(calls@), replaced, xs);
        }
        self.conn = Some(conn);
        (calls, Ghost(g))
    }

    /// `for chunk in chunks { deliver(conn, .., is_orig, chunk)?; }`
    fn give(&self, calls: &mut Vec<Event>, id: u64, orig: bool, chunks: Vec<Vec<u8>>)
        ensures events(calls@) == events(old(calls)@) + data_calls(id as int, orig, chunk_views(chunks@)),
    {
        let ghost head = events(calls@);
        let ghost all = chunk_views(chunks@);
        proof { assert(head + data_calls(id as int, orig, all.take(0)) =~= head); }
        for chunk in it: chunks
            invariant
                all == chunk_views(it.seq()), 0 <= it.index@ <= all.len(),
                events(calls@) == head + data_calls(id as int, orig, all.take(it.index@)),
        {
            let ghost n = it.index@;
            proof { pushed(calls@, Event::Data(id, orig, chunk)); }
            calls.push(Event::Data(id, orig, chunk));
            proof {
                assert(all[n] == chunk@);
                assert(events(calls@) =~= head + data_calls(id as int, orig, all.take(n + 1)));
            }
        }
        proof { assert(all.take(all.len() as int) =~= all); }
    }
}
} // verus!
