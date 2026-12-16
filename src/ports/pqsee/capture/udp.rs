//! PQSee capture/udp.rs, Apache-2.0. Includes the oversize correction.
use super::std_ops::*;
use super::ranges::*;
use std::collections::BTreeMap;
use vstd::prelude::*;
use vstd::std_specs::btree::btree_map_wf;
use crate::protocol::Pqsee::model::*;

verus! {
broadcast use vstd::std_specs::btree::group_btree_axioms;
const MAX_CRYPTO_DATA_SIZE: u64 = 16640;

pub struct CryptoSink {
    pub delivered: u64,
    pub pending: Blocks,
    pub header: Vec<u8>,
    pub length: u64,
    pub forwarded: u64,
    pub finished: bool,
}

proof fn size_prefix(b: Bytes, all: Bytes)
    requires b.len() >= 4, b.is_prefix_of(all),
    ensures size(b) == size(all), b.take(4) == all.take(4), size(b) >= 4,
{
    assert(b.take(4) =~= all.take(4));
}

impl CryptoSink {
    pub open spec fn format(&self, b: Bytes) -> bool {
        if b.len() < 4 {
            self.header@ == b && self.length == 0 && self.forwarded == 0 && !self.finished
        } else {
            &&& self.header@ == b.take(4) && self.length == size(b)
            &&& self.forwarded == (if size(b) > 16640 { 0int }
                else if b.len() >= size(b) { size(b)-4 } else { b.len()-4 })
            &&& self.finished == (size(b) <= 16640 && b.len() >= size(b))
        }
    }

    pub open spec fn well(&self, q: Crypto) -> bool {
        &&& btree_map_wf(&self.pending)
        &&& self.delivered == q.prefix.len()
        &&& self.format(q.prefix)
        &&& rep(self.pending@,q.prefix,q.seen)
    }

    pub fn new() -> (s:Self)
        ensures s.well(start(Kind::Crypto)->Crypto_0),
    {
        Self { delivered: 0, pending: BTreeMap::new(), header: Vec::new(),
            length: 0, forwarded: 0, finished: false }
    }

    pub(in crate::ports::pqsee) fn write(&mut self, offset: u64, data: &[u8], out: &mut Vec<u8>, Ghost(q):Ghost<Crypto>)
        -> (r: Result<(), ()>)
        requires old(self).well(q), old(out)@.len() == 0, offset + data.len() <= u64::MAX,
        ensures exists|post:Crypto| #[trigger] self.well(post)
            && crypto_step(q,post,offset as int,data@,out@,r is Ok),
    {
        let ghost f = overlay(q.seen,offset as int,data@);
        let end = offset.saturating_add(data.len() as u64);
        if data.is_empty() || end <= self.delivered {
            proof {
                assert(f =~= q.seen);
                assert(wire(q.prefix)+out@ =~= wire(q.prefix));
                assert(crypto_step(q,q,offset as int,data@,out@,true));
            }
            return Ok(());
        }
        let mut at = offset.max(self.delivered);
        proof { begin(q.seen,q.prefix,offset as int,data@,at as int); }
        while at < end
            invariant
                offset <= at, self.delivered <= at, end == offset+data.len(),
                self.delivered == q.prefix.len(), self.format(q.prefix), btree_map_wf(&self.pending),
                rep(self.pending@,q.prefix,partial(q.seen,offset as int,data@,at as int)),
            decreases u64::MAX - at,
        {
            if let Some((o, n)) = predecessor(&self.pending,at) {
                let upper = o + n as u64;
                if upper > at {
                    proof { skip_block(self.pending@,q.prefix,q.seen,offset as int,data@,at as int,o); }
                    at = upper;
                    continue;
                }
                proof {
                    assert forall|j:u64| #[trigger] self.pending@.contains_key(j) && j <= at
                        implies j+self.pending@[j]@.len() <= at by {
                        if j < o { assert(j+self.pending@[j]@.len() <= o); }
                    }
                }
            }
            let stop = match successor(&self.pending,at) { Some(o) => o.min(end), None => end };
            proof {
                assert(!self.pending@.contains_key(at));
                assert(clear(self.pending@,at,stop));
            }
            let piece = copy_bytes(&data[(at - offset) as usize..(stop - offset) as usize]);
            proof { fill(self.pending@,q.prefix,q.seen,offset as int,data@,at,stop,piece); }
            self.pending.insert(at, piece);
            at = stop;
        }
        let ghost mut b = q.prefix;
        proof {
            assert(partial(q.seen,offset as int,data@,at as int) =~= f);
            assert(wire(q.prefix)+out@ =~= wire(q.prefix));
        }
        loop
            invariant
                btree_map_wf(&self.pending), self.delivered == b.len(),
                rep(self.pending@,b,f), self.format(b),
                f == overlay(q.seen,offset as int,data@),
                q.prefix.is_prefix_of(b), wire(q.prefix)+out@ == wire(b),
                b.len() == q.prefix.len() || !violation(b),
            ensures self.well(Crypto { seen:f,prefix:b }),
                crypto_step(q,Crypto { seen:f,prefix:b },offset as int,data@,out@,true),
            decreases self.pending@.dom().len(),
        {
            let ghost m = self.pending@;
            let Some(chunk) = self.pending.remove(&self.delivered) else {
                proof {
                    gap(m,b,f,self.delivered);
                    let post = Crypto { seen:f,prefix:b };
                    assert(self.well(post));
                    assert(crypto_step(q,post,offset as int,data@,out@,true));
                }
                break;
            };
            proof { consume(m,b,f,self.delivered); }
            self.delivered += chunk.len() as u64;
            let res = self.deliver(&chunk,out,Ghost(b),Ghost(wire(q.prefix)));
            proof {
                b = b + chunk@;
                assert(q.prefix.is_prefix_of(b));
            }
            if res.is_err() {
                proof {
                    let post = Crypto { seen:f,prefix:b };
                    assert(self.well(post));
                    assert(crypto_step(q,post,offset as int,data@,out@,false));
                }
                return Err(());
            }
        }
        Ok(())
    }

    fn deliver(&mut self, input_bytes: &[u8], out: &mut Vec<u8>,
        Ghost(b): Ghost<Bytes>, Ghost(base): Ghost<Bytes>) -> (r: Result<(), ()>)
        requires old(self).format(b), input_bytes.len() > 0, base + old(out)@ == wire(b),
        ensures self.format(b + input_bytes@), base + out@ == wire(b + input_bytes@),
            (r is Err) == violation(b + input_bytes@),
            self.delivered == old(self).delivered, self.pending == old(self).pending,
    {
        let ghost all = b + input_bytes@;
        let ghost old_bytes = input_bytes@;
        proof {
            assert(MAX_CRYPTO_DATA_SIZE == 16640) by (compute);
            assert(b.is_prefix_of(all));
            if b.len() >= 4 { size_prefix(b,all); }
        }
        if self.finished || self.length > MAX_CRYPTO_DATA_SIZE {
            proof {
                if size(b) <= 16640 { assert(all.take(size(b)) =~= b.take(size(b))); }
            }
            return Err(());
        }
        let mut data = input_bytes;
        while self.header.len() < 4
            invariant
                self.header@.len() <= 4,
                !self.finished, self.length <= 16640,
                self.length == old(self).length, self.forwarded == old(self).forwarded,
                self.pending == old(self).pending, self.delivered == old(self).delivered,
                out@ == old(out)@, base + out@ == wire(b),
                old_bytes == input_bytes@, all == b + old_bytes, old_bytes.len() > 0, b.is_prefix_of(all),
                if b.len() < 4 {
                    self.header@ + data@ == all && self.length == 0 && self.forwarded == 0
                } else {
                    self.header@ == b.take(4) && data@ == old_bytes && self.length == size(b) && 4 <= size(b)
                        && self.forwarded == b.len() - 4 && b.len() < size(b) && size(b) == size(all)
                },
            decreases 4-self.header.len(),
        {
            if data.len() == 0 {
                proof { assert(self.header@ =~= all); assert(all.len() < 4); assert(self.format(all)); }
                return Ok(());
            }
            let b0 = data[0];
            let rest = &data[1..];
            self.header.push(b0);
            data = rest;
            proof { assert(self.header@ + data@ =~= all); }
        }
        proof {
            assert(self.header@ =~= all.take(4));
            assert(size(self.header@) == size(all));
            assert(MAX_CRYPTO_DATA_SIZE == 16640) by (compute);
        }
        if self.length == 0 {
            proof { assert(b.len() < 4); assert(wire(b).len() == 0); }
            let Some(n) = super::handshake::declared_size(&self.header) else { return Err(()) };
            self.length = n as u64;
            if self.length > MAX_CRYPTO_DATA_SIZE {
                return Err(());
            }
            out.extend_from_slice(&[0x16, 0x03, 0x03]);
            out.extend_from_slice(&[(self.length / 256) as u8, (self.length % 256) as u8]);
            proof {
                assert(base.len() == 0 && old(out)@.len() == 0);
                assert(out@ =~= header(size(all)));
            }
            out.extend_from_slice(&self.header);
        } else {
            proof {
                assert(b.len() >= 4);
                assert(b.take(b.len() as int) =~= b);
                assert(all.take(b.len() as int) =~= b);
            }
        }
        let ghost from = 4 + self.forwarded;
        proof {
            assert(self.length == size(all));
            assert(from <= self.length);
            assert(all.take(from) + data@ =~= all);
            assert(base + out@ =~= header(size(all)) + all.take(from));
        }
        let take = ((self.length - 4 - self.forwarded) as usize).min(data.len());
        let ghost prior = out@;
        out.extend_from_slice(&data[..take]);
        self.forwarded += take as u64;
        self.finished = self.forwarded == self.length - 4;
        proof {
            assert(from + take == if all.len() < size(all) { all.len() as int } else { size(all) });
            assert(all.take(from) + data@.take(take as int) =~= all.take(from+take));
            assert(base + out@ =~= (base + prior) + data@.take(take as int));
            assert(base + out@ =~= wire(all));
        }
        if take < data.len() {
            return Err(());
        }
        Ok(())
    }
}
} // verus!
