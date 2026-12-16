//! Per-call witnesses. Only these constructors and the three verified calls
//! can extend the private boundary history. The history erases at compilation.
use vstd::prelude::*;
use super::{coupling::*, record::grows, capture::tls::Handler};
use crate::protocol::Pqsee::model::*;
use crate::protocol::ghost_log_handle::GHist;

verus! {

pub enum Point { Tcp(TcpPort), Tls(TlsPort), Quic(QuicPort) }
impl Point {
    pub open spec fn j(self) -> Journal {
        match self { Point::Tcp(p) => p.journal, Point::Tls(p) => p.journal, Point::Quic(p) => p.journal }
    }
    pub open spec fn view(self) -> State {
        match self {
            Point::Tcp(p) => State::Tcp(p.tcp_view()),
            Point::Tls(p) => State::Tls(p.tls_view()),
            Point::Quic(p) => State::Crypto(p.crypto_view()),
        }
    }
    pub open spec fn coupled(self) -> bool {
        match self { Point::Tcp(p) => p.tcp_inv(), Point::Tls(p) => p.tls_inv(), Point::Quic(p) => p.quic_inv() }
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
    requires old(h)@@.len() > 0, old(h)@@.last() == Point::Tcp(*old(p)), old(p).core.next <= 0x7fff_fffe_0000_0000int, 0 < data.len() <= 0xffff_ffffint,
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
} // verus!
