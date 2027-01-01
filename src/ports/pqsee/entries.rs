//! Exclusive entry boundaries. An internal return is still private until handed to the caller.
use vstd::prelude::*;
use crate::protocol::Pqsee::model::*;
use super::{io::*,coupling::*, record::*, capture::tcp::{chunk_views, growth, held_first, held_to}, capture::flow::{Segment, Event, events}, capture::ike::{Message, Line, line}, capture::dnsside::{Step, given, after, fed, starts, may_start, fits}};

verus! {

impl TcpPort {
    pub fn accept(&mut self, seq:u32, data:&[u8]) -> (r: Vec<Vec<u8>>)
        requires old(self).tcp_inv(), old(self).core.next <= 0x7fff_fffe_0000_0000int,
            0 < data.len() <= 0x7fff_ffffint,
        ensures self.tcp_inv(), grows(old(self).journal,self.journal),
            io_step(old(self).journal,self.journal,Msg::Segment(seq,data@)),
            rx(self.journal.log@@) == rx(old(self).journal.log@@).push(Msg::Segment(seq,data@)),
            tx(self.journal.log@@) == tx(old(self).journal.log@@).push(Msg::Chunks(chunk_views(r@))),
            tcp_step(old(self).tcp_view(),self.tcp_view(),seq,data@,chunk_views(r@)),
            old(self).core.next_seq is Some && !old(self).core.lost && delta(seq,old(self).core.next_seq.unwrap()) > 0 ==> {
                let at = old(self).core.next + delta(seq,old(self).core.next_seq.unwrap());
                let more = growth(old(self).core.pending@,at,data.len() as int);
                &&& self.core.lost == (old(self).core.pending_bytes + more > 4194304)
                &&& !self.core.lost ==> held_first(old(self).core.pending@,self.core.pending@)
                &&& !self.core.lost ==> held_to(self.core.pending@,at,data.len() as int)
            },
    {
        let ghost t = self.tcp_view();
        let receipt: Ghost<Msg> = Ghost(Msg::Segment(seq,data@));
        self.journal.receive_input(receipt);
        let r = self.core.accept(seq,data,Ghost(t.observed));
        let ghost post = self.core.view_at(observe(t,seq,data@));
        let ghost e = Act { input:Some(receipt@), output:Some(Msg::Chunks(chunk_views(r@))) };
        self.journal.record(Ghost(e),Ghost(State::Tcp(post)));
        proof { single(old(self).journal.log@,self.journal,e); }
        self.journal.release_output(Ghost(Msg::Chunks(chunk_views(r@))));
        proof { link(old(self).journal,self.journal,receipt@); }
        r
    }
}

impl QuicPort {
    pub fn write(&mut self, offset:u64, data:&[u8], out:&mut Vec<u8>) -> (r: Result<(),()>)
        requires old(self).quic_inv(), old(out)@.len() == 0, offset + data.len() <= u64::MAX,
        ensures self.quic_inv(), grows(old(self).journal,self.journal),
            io_step(old(self).journal,self.journal,Msg::Fragment(offset as int,data@)),
            rx(self.journal.log@@) == rx(old(self).journal.log@@).push(Msg::Fragment(offset as int,data@)),
            tx(self.journal.log@@) == tx(old(self).journal.log@@).push(Msg::Forward(out@,r is Ok)),
            crypto_step(old(self).crypto_view(),self.crypto_view(),offset as int,data@,out@,r is Ok),
    {
        let ghost q = self.crypto_view();
        let receipt: Ghost<Msg> = Ghost(Msg::Fragment(offset as int,data@));
        self.journal.receive_input(receipt);
        let r = self.core.write(offset,data,out,Ghost(q));
        let ghost post = choose|p:Crypto| #[trigger] self.core.well(p)
            && crypto_step(q,p,offset as int,data@,out@,r is Ok);
        let ghost e = Act { input:Some(receipt@), output:Some(Msg::Forward(out@,r is Ok)) };
        self.journal.record(Ghost(e),Ghost(State::Crypto(post)));
        proof { single(old(self).journal.log@,self.journal,e); }
        self.journal.release_output(Ghost(Msg::Forward(out@,r is Ok)));
        proof { link(old(self).journal,self.journal,receipt@); }
        r
    }
}

proof fn dns_heads(h: Bytes, client: bool)
    ensures dns_fits(h,client) == may_start(h,client),
        dns_due(false,h,client) == (if starts(h,client) == Some(true) { h } else { Seq::<u8>::empty() }),
{
    assert forall|i: int| 0 <= i < h.len() && i < 8 implies #[trigger] dns_byte(h,i,client) == #[trigger] fits(h,i,client) by {}
    if may_start(h,client) {
        assert forall|i: int| 0 <= i < h.len() && i < 8 implies #[trigger] dns_byte(h,i,client) by { assert(fits(h,i,client)); }
    }
    if dns_fits(h,client) {
        assert forall|i: int| 0 <= i < h.len() && i < 8 implies #[trigger] fits(h,i,client) by { assert(dns_byte(h,i,client)); }
    }
}

/// The bytes that the parser gets, if any.
pub open spec fn handed(r: Option<Vec<u8>>) -> Bytes { match r { Some(b) => b@, None => seq![] } }

impl DnsPort {
    /// `deliver_dns`: what the DNS parser is to read now. `known` stays the same on each side,
    /// which the flow component proves of `Connection::from_start`.
    pub fn deliver(&mut self, client: bool, known: bool, chunk: Vec<u8>) -> (r: Option<Vec<u8>>)
        requires old(self).dns_inv(), chunk@.len() > 0,
            dns_side(old(self).dns_view(),client).all.len() > 0 ==> known == dns_side(old(self).dns_view(),client).known,
        ensures self.dns_inv(), grows(old(self).journal,self.journal),
            io_step(old(self).journal,self.journal,Msg::DnsChunk(known,client,chunk@)),
            rx(self.journal.log@@) == rx(old(self).journal.log@@).push(Msg::DnsChunk(known,client,chunk@)),
            tx(self.journal.log@@) == tx(old(self).journal.log@@).push(Msg::Fed(handed(r))),
            dns_step(old(self).dns_view(),self.dns_view(),known,client,chunk@,handed(r)),
    {
        let ghost d = self.dns_view();
        let ghost x = dns_side(d,client);
        let ghost b = chunk@;
        let receipt: Ghost<Msg> = Ghost(Msg::DnsChunk(known,client,b));
        self.journal.receive_input(receipt);
        proof { assert(after(self.core.of(client),x.all,known,client)); }
        let step = #[verus_spec(with Ghost(x.all))] self.core.deliver(client,known,chunk);
        let r = match step { Step::Feed(bytes) => Some(bytes), _ => None };
        let ghost y = DnsSide { known, all: x.all+b, given: x.given+handed(r) };
        let ghost post = if client { Dns { client:y, ..d } } else { Dns { server:y, ..d } };
        proof {
            assert(given(step) =~= handed(r));
            assert(dns_side(post,client) == y && dns_side(post,!client) == dns_side(d,!client));
            dns_heads(y.all,client);
            assert(y.given == fed(self.core.of(client),y.all));
            assert(y.given =~= dns_due(known,y.all,client));
        }
        let ghost e = Act { input:Some(receipt@), output:Some(Msg::Fed(handed(r))) };
        self.journal.record(Ghost(e),Ghost(State::Dns(post)));
        proof { single(old(self).journal.log@,self.journal,e); }
        self.journal.release_output(Ghost(Msg::Fed(handed(r))));
        proof { link(old(self).journal,self.journal,receipt@); }
        r
    }
}

impl FlowPort {
    pub fn packet(&mut self, seg: &Segment) -> (r: Vec<Event>)
        requires old(self).flow_inv(), old(self).core.bounded(), seg.payload@.len() <= 0x7fff_ffff,
        ensures self.flow_inv(), grows(old(self).journal,self.journal),
            io_step(old(self).journal,self.journal,Msg::Packet(seg@)),
            rx(self.journal.log@@) == rx(old(self).journal.log@@).push(Msg::Packet(seg@)),
            tx(self.journal.log@@) == tx(old(self).journal.log@@).push(Msg::Calls(events(r@))),
            flow_step(old(self).flow_view(),self.flow_view(),Msg::Packet(seg@),events(r@)),
    {
        let ghost f = self.flow_view();
        let receipt: Ghost<Msg> = Ghost(Msg::Packet(seg@));
        self.journal.receive_input(receipt);
        let (r,post) = self.core.packet(seg,Ghost(f));
        let ghost e = Act { input:Some(receipt@), output:Some(Msg::Calls(events(r@))) };
        self.journal.record(Ghost(e),Ghost(State::Flow(post@)));
        proof { single(old(self).journal.log@,self.journal,e); }
        self.journal.release_output(Ghost(Msg::Calls(events(r@))));
        proof { link(old(self).journal,self.journal,receipt@); }
        r
    }

    /// The connection is removed: its timeout, a full table, or the end of the capture.
    pub fn expire(&mut self) -> (r: Vec<Event>)
        requires old(self).flow_inv(),
        ensures self.flow_inv(), grows(old(self).journal,self.journal),
            io_step(old(self).journal,self.journal,Msg::Expire),
            rx(self.journal.log@@) == rx(old(self).journal.log@@).push(Msg::Expire),
            tx(self.journal.log@@) == tx(old(self).journal.log@@).push(Msg::Calls(events(r@))),
            flow_step(old(self).flow_view(),self.flow_view(),Msg::Expire,events(r@)),
    {
        let ghost f = self.flow_view();
        let receipt: Ghost<Msg> = Ghost(Msg::Expire);
        self.journal.receive_input(receipt);
        let (r,post) = self.core.expire(Ghost(f));
        let ghost e = Act { input:Some(receipt@), output:Some(Msg::Calls(events(r@))) };
        self.journal.record(Ghost(e),Ghost(State::Flow(post@)));
        proof { single(old(self).journal.log@,self.journal,e); }
        self.journal.release_output(Ghost(Msg::Calls(events(r@))));
        proof { link(old(self).journal,self.journal,receipt@); }
        r
    }
}

impl IkePort {
    /// One IKE_SA_INIT message of the negotiation.
    pub fn datagram(&mut self, message: Message) -> (r: Option<Line>)
        requires old(self).ike_inv(),
        ensures self.ike_inv(), grows(old(self).journal,self.journal),
            io_step(old(self).journal,self.journal,Msg::Note(message.response,message@)),
            rx(self.journal.log@@) == rx(old(self).journal.log@@).push(Msg::Note(message.response,message@)),
            tx(self.journal.log@@) == tx(old(self).journal.log@@).push(Msg::Logged(line(r))),
            ike_step(old(self).ike_view(),self.ike_view(),Msg::Note(message.response,message@),line(r)),
    {
        let ghost q = self.ike_view();
        let receipt: Ghost<Msg> = Ghost(Msg::Note(message.response,message@));
        self.journal.receive_input(receipt);
        let (r,post) = self.core.datagram(message,Ghost(q));
        let ghost e = Act { input:Some(receipt@), output:Some(Msg::Logged(line(r))) };
        self.journal.record(Ghost(e),Ghost(State::Ike(post@)));
        proof { single(old(self).journal.log@,self.journal,e); }
        self.journal.release_output(Ghost(Msg::Logged(line(r))));
        proof { link(old(self).journal,self.journal,receipt@); }
        r
    }

    /// The wait is over, or the capture.
    pub fn end(&mut self) -> (r: Option<Line>)
        requires old(self).ike_inv(),
        ensures self.ike_inv(), grows(old(self).journal,self.journal),
            io_step(old(self).journal,self.journal,Msg::Finish),
            rx(self.journal.log@@) == rx(old(self).journal.log@@).push(Msg::Finish),
            tx(self.journal.log@@) == tx(old(self).journal.log@@).push(Msg::Logged(line(r))),
            ike_step(old(self).ike_view(),self.ike_view(),Msg::Finish,line(r)),
    {
        let ghost q = self.ike_view();
        let receipt: Ghost<Msg> = Ghost(Msg::Finish);
        self.journal.receive_input(receipt);
        let (r,post) = self.core.end(Ghost(q));
        let ghost e = Act { input:Some(receipt@), output:Some(Msg::Logged(line(r))) };
        self.journal.record(Ghost(e),Ghost(State::Ike(post@)));
        proof { single(old(self).journal.log@,self.journal,e); }
        self.journal.release_output(Ghost(Msg::Logged(line(r))));
        proof { link(old(self).journal,self.journal,receipt@); }
        r
    }
}

proof fn single(previous:crate::protocol::ghost_log_handle::GLog<P>, j:Journal, e:Act)
    requires e.input is Some, e.output is Some,
        rx(j.log@@) == rx(previous@)+burst(e.input), tx(j.log@@) == tx(previous@)+burst(e.output),
    ensures rx(j.log@@) == rx(previous@).push(e.input.unwrap()),
        tx(j.log@@) == tx(previous@).push(e.output.unwrap()),
{
    assert(rx(j.log@@) =~= rx(previous@).push(e.input.unwrap()));
    assert(tx(j.log@@) =~= tx(previous@).push(e.output.unwrap()));
}
} // verus!
