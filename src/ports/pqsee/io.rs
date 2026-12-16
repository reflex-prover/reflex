//! Host histories and the library's boundary records. Neither is computed from the log.
use vstd::prelude::*;
use crate::protocol::ghost_log_handle::GHist;
use crate::protocol::ghost_log_io::*;
use crate::protocol::Pqsee::model::*;
use super::{coupling::*,record::*};

verus! {

pub struct Channel {
    pub host: Tracked<GHist<Msg>>,
    pub boundary: Tracked<IoRec<Msg>>,
}
impl Channel {
    pub open spec fn matches_log(&self, messages:Seq<Msg>) -> bool {
        self.host@@ == messages && self.boundary@@ == self.host@@
    }
    pub fn new() -> (c:Self)
        ensures c.matches_log(seq![]),
    {
        let tracked h:GHist<Msg> = GHist::new(seq![]);
        let tracked b:IoRec<Msg> = IoRec::new();
        Self { host: Tracked(h), boundary: Tracked(b) }
    }
}

impl Journal {
    pub open spec fn io_ok(&self) -> bool {
        self.sent.matches_log(tx(self.log@@)) && self.received.matches_log(rx(self.log@@))
    }
    pub fn receive_input(&mut self, Ghost(m):Ghost<Msg>)
        requires old(self).io_ok(), input(m),
        ensures self.log == old(self).log, self.sent == old(self).sent,
            self.received.matches_log(rx(self.log@@).push(m)),
    {
        proof {
            self.received.host.borrow_mut().push(m);
            self.received.boundary.borrow_mut().cross(seq![m]);
            assert(self.received.boundary@@ =~= self.received.host@@);
        }
    }

    pub open spec fn ready(&self,m:Msg) -> bool {
        &&& self.closed() && sent_last(self.log@@,m)
        &&& self.received.matches_log(rx(self.log@@))
        &&& self.sent.boundary@@ == self.sent.host@@
        &&& tx(self.log@@) == self.sent.host@@.push(m)
    }

    pub fn release_output(&mut self, Ghost(m):Ghost<Msg>)
        requires old(self).ready(m),
        ensures self.log == old(self).log, self.received == old(self).received, self.io_ok(),
            self.sent.host@@ == old(self).sent.host@@.push(m),
    {
        proof {
            self.sent.boundary.borrow_mut().cross(seq![m]);
            self.sent.host.borrow_mut().push(m);
            assert(self.sent.boundary@@ =~= self.sent.host@@);
        }
    }
}

pub open spec fn io_step(a:Journal,b:Journal,m:Msg) -> bool {
    let outputs = gain(tx(a.log@@),tx(b.log@@));
    &&& sent_gains(a.sent.host@@,b.sent.host@@,outputs)
    &&& recvd_gains(a.received.host@@,b.received.host@@,seq![m])
    &&& sent_equal(a.sent.boundary@@,b.sent.boundary@@,|v:Msg|v,outputs)
    &&& recvd_equal(a.received.boundary@@,b.received.boundary@@,|v:Msg|v,gain(rx(a.log@@),rx(b.log@@)))
}

pub proof fn link(a:Journal,b:Journal,m:Msg)
    requires a.io_ok(), b.io_ok(), grows(a,b), rx(b.log@@) == rx(a.log@@).push(m),
    ensures io_step(a,b,m),
{
    let txs = gain(tx(a.log@@),tx(b.log@@));
    let rxs = gain(rx(a.log@@),rx(b.log@@));
    lemma_gain_crossed(tx(a.log@@),tx(b.log@@));
    assert(rx(a.log@@)+seq![m] =~= rx(b.log@@));
    assert(txs.map_values(|v:Msg|v) =~= txs);
    assert(rxs.map_values(|v:Msg|v) =~= rxs);
}
} // verus!
