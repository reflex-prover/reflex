//! Exclusive entry boundaries. An internal return is still private until handed to the caller.
use vstd::prelude::*;
use crate::protocol::Pqsee::model::*;
use super::{io::*,coupling::*, record::*, capture::tcp::{chunk_views, growth, held_first}};

verus! {

impl TcpPort {
    pub fn accept(&mut self, seq:u32, data:&[u8]) -> (r: Vec<Vec<u8>>)
        requires old(self).tcp_inv(), old(self).core.next <= 0x7fff_fffe_0000_0000int,
            0 < data.len() <= 0xffff_ffffint,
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
