//! PQSee capture/tls.rs, Apache-2.0. Body handlers are supplied by the host.
use vstd::prelude::*;
use super::std_ops::copy_bytes;
use super::handshake::{first_message, consumed, scan_from, frame_size};
use crate::protocol::Pqsee::model::{Bytes, complete, size};

verus! {

pub enum HandshakeError { Io(()), Malformed }

pub trait Handler {
    fn handshake_message(&mut self, orig: bool, ty: u8, body: &[u8], stopped: &mut bool,
        flipped: &mut bool) -> Result<(),HandshakeError>;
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

    pub fn handshake_data<H:Handler>(&mut self, ctx: &mut H, is_orig: bool, data: &[u8]) -> (r:Result<(),()>)
        requires !old(self).stopped,
            old(self).handshake@[is_orig as int]@.len() + data.len() <= isize::MAX,
        ensures ({
            let d = is_orig as int;
            let b = old(self).handshake@[d]@ + data@;
            &&& r is Err ==> self.handshake@[d]@ == b && self.handshake@[1-d]@ == old(self).handshake@[1-d]@
            &&& r is Ok && self.stopped ==> self.handshake@[d]@.len() == 0
            &&& r is Ok && !self.stopped ==> self.handshake@[d]@ == b.skip(scan_from(b,0))
                && !complete(self.handshake@[d]@) && self.handshake@[1-d]@ == old(self).handshake@[1-d]@
        }),
    {
        let side = is_orig as usize;
        self.handshake[side].extend_from_slice(data);
        let ghost b = self.handshake@[side as int]@;
        let whole = consumed(&self.handshake[side]);
        let mut at = 0usize;
        loop
            invariant_except_break !self.stopped,
            invariant
                side == is_orig as int,
                self.handshake@[side as int]@ == b,
                self.handshake@[1-side as int]@ == old(self).handshake@[1-side as int]@,
                b == old(self).handshake@[side as int]@ + data@,
                at <= b.len() <= isize::MAX,
                whole == scan_from(b,0), scan_from(b,at as int) == whole,
            ensures !self.stopped ==> whole == at && !complete(b.skip(whole as int)),
            decreases b.len()-at,
        {
            let buffer = &self.handshake[side][at..];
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
            match ctx.handshake_message(is_orig, msg_type, &body, &mut self.stopped, &mut self.flipped) {
                Ok(()) => {}
                Err(HandshakeError::Io(e)) => return Err(e),
                Err(HandshakeError::Malformed) => {
                    ctx.violation(false)?;
                    self.stopped = true;
                    self.handshake = [Vec::new(), Vec::new()];
                    return Ok(());
                }
            }
            let is_client = is_orig ^ self.flipped;
            ctx.handshake_message_event(is_client, msg_type);
            if self.stopped {
                break;
            }
        }
        if self.stopped {
            self.handshake[side] = Vec::new();
        } else {
            drain(&mut self.handshake[side], whole);
        }
        Ok(())
    }
}
} // verus!
