//! Per-call witnesses. Only these constructors and the verified calls
//! can extend the private boundary history. The history erases at compilation.
use vstd::prelude::*;
use super::{coupling::*, record::grows, capture::tls::Handler, capture::flow::{Segment, Event}, capture::ike::{Message, Line}};
use crate::protocol::Pqsee::model::*;
use crate::protocol::ghost_log_handle::GHist;

verus! {

pub enum Point { Tcp(TcpPort), Tls(TlsPort), Quic(QuicPort), Dns(DnsPort), Flow(FlowPort), Ike(IkePort) }
impl Point {
    pub open spec fn j(self) -> Journal {
        match self { Point::Tcp(p) => p.journal, Point::Tls(p) => p.journal, Point::Quic(p) => p.journal, Point::Dns(p) => p.journal, Point::Flow(p) => p.journal, Point::Ike(p) => p.journal }
    }
    pub open spec fn view(self) -> State {
        match self {
            Point::Tcp(p) => State::Tcp(p.tcp_view()),
            Point::Tls(p) => State::Tls(p.tls_view()),
            Point::Quic(p) => State::Crypto(p.crypto_view()),
            Point::Dns(p) => State::Dns(p.dns_view()),
            Point::Flow(p) => State::Flow(p.flow_view()),
            Point::Ike(p) => State::Ike(p.ike_view()),
        }
    }
    pub open spec fn coupled(self) -> bool {
        match self { Point::Tcp(p) => p.tcp_inv(), Point::Tls(p) => p.tls_inv(), Point::Quic(p) => p.quic_inv(), Point::Dns(p) => p.dns_inv(), Point::Flow(p) => p.flow_inv(), Point::Ike(p) => p.ike_inv() }
    }
}

pub open spec fn chain_ok(k:Kind, v:Seq<Point>) -> bool {
    &&& v.len() > 0 && v[0].j().log@@ == seq![]
    &&& forall|i:int| 0 <= i < v.len() ==> (#[trigger] v[i]).coupled() && v[i].j().log@.start() == start(k)
    &&& forall|i:int| 0 <= i < v.len()-1 ==> grows((#[trigger] v[i]).j(),v[i+1].j())
}

pub tracked struct Execution {
    ghost k: Kind,
    tracked calls: GHist<Point>,
}

impl Execution {
    pub closed spec fn cfg(&self) -> Kind { self.k }
    pub closed spec fn view(&self) -> Seq<Point> { self.calls@ }
    #[verifier::type_invariant]
    spec fn inv(self) -> bool { chain_ok(self.k,self.calls@) }

    pub proof fn facts(tracked &self)
        ensures chain_ok(self.cfg(),self@),
    { use_type_invariant(self); }

    proof fn begin(k:Kind,p:Point) -> (tracked a:Self)
        requires p.coupled(), p.j().log@@ == seq![], p.j().log@.start() == start(k),
        ensures a.cfg() == k, a@ == seq![p],
    {
        let tracked calls:GHist<Point> = GHist::new(seq![p]);
        Self { k,calls }
    }

    proof fn append(tracked &mut self,p:Point)
        requires p.coupled(), grows(old(self)@.last().j(),p.j()),
        ensures self@ == old(self)@.push(p), self.cfg() == old(self).cfg(),
    {
        use_type_invariant(&*self);
        let v = self.calls@;
        let n = v.len() as int;
        assert(v[n-1].j().log@.start() == start(self.k));
        assert forall|i:int| 0 <= i < n+1 implies (#[trigger] v.push(p)[i]).coupled()
            && v.push(p)[i].j().log@.start() == start(self.k) by {
            if i < n { assert(v[i].coupled()); }
        }
        assert forall|i:int| 0 <= i < n implies grows((#[trigger] v.push(p)[i]).j(),v.push(p)[i+1].j()) by {
            if i < n-1 { assert(grows(v[i].j(),v[i+1].j())); }
        }
        self.calls.push(p);
    }
}

pub fn start_tcp(seq:Option<u32>) -> (r:(TcpPort,Tracked<Execution>))
    ensures r.1@.cfg() == Kind::Tcp(seq), r.1@@ == seq![Point::Tcp(r.0)], r.0.tcp_inv(),
{
    let p = TcpPort::new(seq);
    let tracked h = Execution::begin(Kind::Tcp(seq),Point::Tcp(p));
    (p,Tracked(h))
}

pub fn run_tcp(p:&mut TcpPort,h:&mut Tracked<Execution>,seq:u32,data:&[u8]) -> Vec<Vec<u8>>
    requires old(h)@@.len() > 0, old(h)@@.last() == Point::Tcp(*old(p)), old(p).core.next <= 0x7fff_fffe_0000_0000int, 0 < data.len() <= 0x7fff_ffffint,
    ensures h@@ == old(h)@@.push(Point::Tcp(*p)), h@.cfg() == old(h)@.cfg(), p.tcp_inv(),
{
    proof {
        h.borrow().facts();
        assert(h@@[h@@.len()-1].coupled());
    }
    let r = p.accept(seq,data);
    proof { h.borrow_mut().append(Point::Tcp(*p)); }
    r
}

pub fn start_tls() -> (r:(TlsPort,Tracked<Execution>))
    ensures r.1@.cfg() == Kind::Tls, r.1@@ == seq![Point::Tls(r.0)], r.0.tls_inv(),
{
    let p = TlsPort::new();
    let tracked h = Execution::begin(Kind::Tls,Point::Tls(p));
    (p,Tracked(h))
}

pub fn run_tls<H:Handler>(p:&mut TlsPort,h:&mut Tracked<Execution>,ctx:&mut H,side:bool,data:&[u8]) -> Result<(),()>
    requires old(h)@@.len() > 0, old(h)@@.last() == Point::Tls(*old(p)), !old(p).tls_view().halted, !old(p).core.stopped,
        old(p).core.handshake@[side as int]@.len()+data.len() <= isize::MAX,
    ensures h@@ == old(h)@@.push(Point::Tls(*p)), h@.cfg() == old(h)@.cfg(), p.tls_inv(),
{
    proof {
        h.borrow().facts();
        assert(h@@[h@@.len()-1].coupled());
    }
    let r = p.handshake_data(ctx,side,data);
    proof { h.borrow_mut().append(Point::Tls(*p)); }
    r
}

pub fn start_quic() -> (r:(QuicPort,Tracked<Execution>))
    ensures r.1@.cfg() == Kind::Crypto, r.1@@ == seq![Point::Quic(r.0)], r.0.quic_inv(),
{
    let p = QuicPort::new();
    let tracked h = Execution::begin(Kind::Crypto,Point::Quic(p));
    (p,Tracked(h))
}

pub fn run_quic(p:&mut QuicPort,h:&mut Tracked<Execution>,offset:u64,data:&[u8],out:&mut Vec<u8>) -> Result<(),()>
    requires old(h)@@.len() > 0, old(h)@@.last() == Point::Quic(*old(p)), old(out)@.len() == 0, offset + data.len() <= u64::MAX,
    ensures h@@ == old(h)@@.push(Point::Quic(*p)), h@.cfg() == old(h)@.cfg(), p.quic_inv(),
{
    proof {
        h.borrow().facts();
        assert(h@@[h@@.len()-1].coupled());
    }
    let r = p.write(offset,data,out);
    proof { h.borrow_mut().append(Point::Quic(*p)); }
    r
}

pub fn start_dns() -> (r:(DnsPort,Tracked<Execution>))
    ensures r.1@.cfg() == Kind::Dns, r.1@@ == seq![Point::Dns(r.0)], r.0.dns_inv(),
{
    let p = DnsPort::new();
    let tracked h = Execution::begin(Kind::Dns,Point::Dns(p));
    (p,Tracked(h))
}

pub fn run_dns(p:&mut DnsPort,h:&mut Tracked<Execution>,client:bool,known:bool,chunk:Vec<u8>) -> Option<Vec<u8>>
    requires old(h)@@.len() > 0, old(h)@@.last() == Point::Dns(*old(p)), chunk@.len() > 0,
        dns_side(old(p).dns_view(),client).all.len() > 0 ==> known == dns_side(old(p).dns_view(),client).known,
    ensures h@@ == old(h)@@.push(Point::Dns(*p)), h@.cfg() == old(h)@.cfg(), p.dns_inv(),
{
    proof {
        h.borrow().facts();
        assert(h@@[h@@.len()-1].coupled());
    }
    let r = p.deliver(client,known,chunk);
    proof { h.borrow_mut().append(Point::Dns(*p)); }
    r
}

pub fn start_flow(extended:bool) -> (r:(FlowPort,Tracked<Execution>))
    ensures r.1@.cfg() == Kind::Flow, r.1@@ == seq![Point::Flow(r.0)], r.0.flow_inv(),
{
    let p = FlowPort::new(extended);
    let tracked h = Execution::begin(Kind::Flow,Point::Flow(p));
    (p,Tracked(h))
}

pub fn run_flow(p:&mut FlowPort,h:&mut Tracked<Execution>,seg:&Segment) -> Vec<Event>
    requires old(h)@@.len() > 0, old(h)@@.last() == Point::Flow(*old(p)), old(p).core.bounded(), seg.payload@.len() <= 0x7fff_ffff,
    ensures h@@ == old(h)@@.push(Point::Flow(*p)), h@.cfg() == old(h)@.cfg(), p.flow_inv(),
{
    proof {
        h.borrow().facts();
        assert(h@@[h@@.len()-1].coupled());
    }
    let r = p.packet(seg);
    proof { h.borrow_mut().append(Point::Flow(*p)); }
    r
}

pub fn run_expire(p:&mut FlowPort,h:&mut Tracked<Execution>) -> Vec<Event>
    requires old(h)@@.len() > 0, old(h)@@.last() == Point::Flow(*old(p)),
    ensures h@@ == old(h)@@.push(Point::Flow(*p)), h@.cfg() == old(h)@.cfg(), p.flow_inv(),
{
    proof {
        h.borrow().facts();
        assert(h@@[h@@.len()-1].coupled());
    }
    let r = p.expire();
    proof { h.borrow_mut().append(Point::Flow(*p)); }
    r
}

pub fn start_ike() -> (r:(IkePort,Tracked<Execution>))
    ensures r.1@.cfg() == Kind::Ike, r.1@@ == seq![Point::Ike(r.0)], r.0.ike_inv(),
{
    let p = IkePort::new();
    let tracked h = Execution::begin(Kind::Ike,Point::Ike(p));
    (p,Tracked(h))
}

pub fn run_ike(p:&mut IkePort,h:&mut Tracked<Execution>,message:Message) -> Option<Line>
    requires old(h)@@.len() > 0, old(h)@@.last() == Point::Ike(*old(p)),
    ensures h@@ == old(h)@@.push(Point::Ike(*p)), h@.cfg() == old(h)@.cfg(), p.ike_inv(),
{
    proof {
        h.borrow().facts();
        assert(h@@[h@@.len()-1].coupled());
    }
    let r = p.datagram(message);
    proof { h.borrow_mut().append(Point::Ike(*p)); }
    r
}

pub fn run_ike_end(p:&mut IkePort,h:&mut Tracked<Execution>) -> Option<Line>
    requires old(h)@@.len() > 0, old(h)@@.last() == Point::Ike(*old(p)),
    ensures h@@ == old(h)@@.push(Point::Ike(*p)), h@.cfg() == old(h)@.cfg(), p.ike_inv(),
{
    proof {
        h.borrow().facts();
        assert(h@@[h@@.len()-1].coupled());
    }
    let r = p.end();
    proof { h.borrow_mut().append(Point::Ike(*p)); }
    r
}
} // verus!
