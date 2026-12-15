//! PQSee capture/tls.rs, Apache-2.0. Body handlers are supplied by the host.
use vstd::prelude::*;
use super::super::{record::*,coupling::*,io::*};
use crate::protocol::Pqsee::model::{Tls as Frame, State, Act, Msg, Status, put, idle};
use super::std_ops::copy_bytes;
use super::handshake::{first_message, consumed, scan_from, frame_size};
use crate::protocol::Pqsee::model::{Bytes, complete, size};

verus! {

pub enum HandshakeError { Io(()), Malformed }

pub trait Handler {
    fn handshake_message(&mut self, orig: bool, ty: u8, body: &[u8], stopped: &mut bool,
        flipped: &mut bool, ledger: Ghost<Journal>) -> Result<(),HandshakeError>
        requires ledger@.closed(), ledger@.io_ok(),
            sent_last(ledger@.log@@, Msg::Dispatch(orig,ty,body@));
    fn violation(&mut self, skip: bool) -> Result<(),()>;
    fn handshake_message_event(&mut self, client: bool, ty: u8);
}

#[verifier::external_body]
fn drain(v: &mut Vec<u8>, n: usize)
    requires n <= old(v)@.len(),
    ensures v@ == old(v)@.skip(n as int),
{ v.drain(..n); }

pub struct Tls {
    pub handshake: [Vec<u8>;2],
    pub stopped: bool,
    pub flipped: bool,
}

impl Tls {
    pub fn new() -> (r:Self)
        ensures !r.stopped, r.handshake@[0]@ == seq![], r.handshake@[1]@ == seq![],
    {
        Self { handshake: [Vec::new(), Vec::new()], stopped: false, flipped: false }
    }

}

impl TlsPort {
    pub fn handshake_data<H:Handler>(&mut self, ctx: &mut H, is_orig: bool, data: &[u8]) -> (r:Result<(),()>)
        requires old(self).tls_inv(), !old(self).tls_view().halted, !old(self).core.stopped,
            old(self).core.handshake@[is_orig as int]@.len() + data.len() <= isize::MAX,
        ensures self.tls_inv(), grows(old(self).journal,self.journal),
            io_step(old(self).journal,self.journal,Msg::Handshake(is_orig,data@)),
            rx(self.journal.log@@) == rx(old(self).journal.log@@).push(Msg::Handshake(is_orig,data@)),
            tx(self.journal.log@@).len() > tx(old(self).journal.log@@).len(),
            (if r is Err { tx(self.journal.log@@).last() == Msg::End(Status::Io) }
                else if !self.core.stopped { tx(self.journal.log@@).last() == Msg::End(Status::Normal) }
                else { tx(self.journal.log@@).last() == Msg::End(Status::Stop)
                    || tx(self.journal.log@@).last() == Msg::End(Status::Malformed) }),
            self.tls_view().halted == (r is Err || self.core.stopped),
            ({
            let d = is_orig as int;
            let b = old(self).core.handshake@[d]@ + data@;
            &&& r is Err ==> self.core.handshake@[d]@ == b && self.core.handshake@[1-d]@ == old(self).core.handshake@[1-d]@
            &&& r is Ok && self.core.stopped ==> self.core.handshake@[d]@.len() == 0
            &&& r is Ok && !self.core.stopped ==> self.core.handshake@[d]@ == b.skip(scan_from(b,0))
                && !complete(self.core.handshake@[d]@) && self.core.handshake@[1-d]@ == old(self).core.handshake@[1-d]@
        }),
    {
        let ghost origin = self.journal;
        let ghost t = self.tls_view();
        let ghost receipt = Msg::Handshake(is_orig,data@);
        self.journal.receive_input(Ghost(receipt));
        let side = is_orig as usize;
        self.core.handshake[side].extend_from_slice(data);
        let ghost b = self.core.handshake@[side as int]@;
        let ghost feed = Frame { active: Some(is_orig), ..put(t,is_orig,b) };
        proof {
            if is_orig { assert(b == t.b + data@); } else { assert(b == t.a + data@); }
            assert(b == crate::protocol::Pqsee::model::buf(t,is_orig)+data@);
            assert(self.journal.state() == State::Tls(t));
        }
        self.journal.record(Ghost(Act { input:Some(receipt),output:None }),Ghost(State::Tls(feed)));
        proof { assert(rx(self.journal.log@@) =~= rx(origin.log@@).push(receipt)); }
        let whole = consumed(&self.core.handshake[side]);
        let mut at = 0usize;
        loop
            invariant_except_break !self.core.stopped,
            invariant
                side == is_orig as int, self.journal.closed(), self.journal.io_ok(), origin.io_ok(),
                origin == old(self).journal, grows(origin,self.journal),
                receipt == Msg::Handshake(is_orig,data@),
                rx(self.journal.log@@) == rx(origin.log@@).push(receipt),
                feed.active == Some(is_orig), !feed.halted,
                feed.a == self.core.handshake@[0]@, feed.b == self.core.handshake@[1]@,
                self.journal.state() == State::Tls(Frame { at: at as int, waiting:self.core.stopped, ..feed }),
                self.core.handshake@[side as int]@ == b,
                self.core.handshake@[1-side as int]@ == old(self).core.handshake@[1-side as int]@,
                b == old(self).core.handshake@[side as int]@ + data@,
                at <= b.len() <= isize::MAX,
                whole == scan_from(b,0), scan_from(b,at as int) == whole,
            ensures !self.core.stopped ==> whole == at && !complete(b.skip(whole as int)),
            decreases b.len()-at,
        {
            let buffer = &self.core.handshake[side][at..];
            proof {
                assert(buffer@ == b.subrange(at as int,b.len() as int));
                reveal_with_fuel(scan_from, 2);
            }
            let Some((msg_type, end)) = first_message(buffer) else {
                proof {
                    assert(whole == at);
                    assert(!complete(b.skip(whole as int)));
                }
                break;
            };
            let body = copy_bytes(&buffer[4..end]);
            proof {
                assert(complete(buffer@) && msg_type == buffer@[0] && body@ == buffer@.subrange(4,size(buffer@)));
                assert(scan_from(b,at+end) == whole);
            }
            at += end;
            let ghost prior = self.journal;
            let ghost pending = Frame { at:at as int, waiting:true, ..feed };
            let ghost msg = Msg::Dispatch(is_orig,msg_type,body@);
            self.journal.record(Ghost(Act { input:None,output:Some(msg) }),Ghost(State::Tls(pending)));
            proof { chain(origin,prior,self.journal); assert(rx(self.journal.log@@) =~= rx(prior.log@@)); }
            proof { assert(tx(self.journal.log@@) =~= tx(prior.log@@).push(msg)); }
            match self.dispatch(ctx, is_orig, msg_type, &body) {
                Ok(()) => {}
                Err(HandshakeError::Io(e)) => {
                    self.finish_call(Ghost(Status::Io),Ghost(origin),Ghost(receipt));
                    return Err(e);
                }
                Err(HandshakeError::Malformed) => {
                    if let Err(e) = ctx.violation(false) {
                        self.finish_call(Ghost(Status::Io),Ghost(origin),Ghost(receipt));
                        return Err(e);
                    }
                    self.core.stopped = true;
                    self.core.handshake = [Vec::new(), Vec::new()];
                    self.finish_call(Ghost(Status::Malformed),Ghost(origin),Ghost(receipt));
                    return Ok(());
                }
            }
            let is_client = is_orig ^ self.core.flipped;
            ctx.handshake_message_event(is_client, msg_type);
            if self.core.stopped {
                break;
            }
            let ghost prev = self.journal;
            self.journal.record(Ghost(Act { input:None,output:None }),
                Ghost(State::Tls(Frame { waiting:false, ..pending })));
            proof { chain(origin,prev,self.journal); assert(rx(self.journal.log@@) =~= rx(prev.log@@)); }
        }
        if self.core.stopped {
            self.core.handshake[side] = Vec::new();
        } else {
            drain(&mut self.core.handshake[side], whole);
        }
        self.finish_call(Ghost(if self.core.stopped { Status::Stop } else { Status::Normal }),Ghost(origin),Ghost(receipt));
        Ok(())
    }

    fn dispatch<H:Handler>(&mut self, ctx:&mut H, side:bool, ty:u8, bytes:&[u8]) -> (r:Result<(),HandshakeError>)
        requires old(self).journal.ready(Msg::Dispatch(side,ty,bytes@)),
        ensures self.journal.io_ok(), self.journal.log == old(self).journal.log,
            self.core.handshake == old(self).core.handshake,
    {
        self.journal.release_output(Ghost(Msg::Dispatch(side,ty,bytes@)));
        ctx.handshake_message(side,ty,bytes,&mut self.core.stopped,&mut self.core.flipped,
            Ghost(self.journal))
    }

    fn finish_call(&mut self, Ghost(status):Ghost<Status>, Ghost(origin):Ghost<Journal>, Ghost(receipt):Ghost<Msg>)
        requires old(self).journal.closed(), grows(origin,old(self).journal),
            old(self).journal.io_ok(), origin.io_ok(), rx(old(self).journal.log@@) == rx(origin.log@@).push(receipt),
            old(self).journal.state() is Tls,
            ({
                let t = old(self).journal.state()->Tls_0;
                let post = idle(Frame { a:old(self).core.handshake@[0]@, b:old(self).core.handshake@[1]@, ..t },
                    !(status is Normal));
                &&& old(self).core.stopped ==> !(status is Normal)
                &&& crate::protocol::Pqsee::model::tls_step(t,post,Act { input:None, output:Some(Msg::End(status)) })
            }),
        ensures self.tls_inv(), grows(origin,self.journal), io_step(origin,self.journal,receipt), self.core == old(self).core,
            rx(self.journal.log@@) == rx(old(self).journal.log@@),
            tx(self.journal.log@@) == tx(old(self).journal.log@@).push(Msg::End(status)),
            tx(self.journal.log@@).len() > tx(origin.log@@).len(),
            self.tls_view().halted == !(status is Normal),
    {
        let ghost t = self.journal.state()->Tls_0;
        let ghost post = idle(Frame { a:self.core.handshake@[0]@, b:self.core.handshake@[1]@, ..t }, !(status is Normal));
        let ghost prev = self.journal;
        self.journal.record(Ghost(Act {input:None, output:Some(Msg::End(status))}), Ghost(State::Tls(post)));
        proof {
            chain(origin,prev,self.journal);
            assert(rx(self.journal.log@@) =~= rx(prev.log@@));
            assert(tx(self.journal.log@@) =~= tx(prev.log@@).push(Msg::End(status)));
        }
        self.journal.release_output(Ghost(Msg::End(status)));
        proof { link(origin,self.journal,receipt); }
    }
}
} // verus!
