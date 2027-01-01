//! PQSee capture/tcp.rs, Apache-2.0. See port-audit.md.
use super::std_ops::*;
use std::collections::BTreeMap;
use vstd::prelude::*;
use vstd::std_specs::btree::btree_map_wf;
use crate::protocol::Pqsee::model::*;

verus! {
broadcast use vstd::std_specs::btree::group_btree_axioms;

const MAX_PENDING: usize = 4 << 20;
const SEGMENT_OVERHEAD: usize = 96;

pub struct Endpoint {
    pub next_seq: Option<u32>,
    pub next: u64,
    pub pending: Blocks,
    pub pending_bytes: usize,
    pub lost: bool,
    pub size: u64,
}

pub open spec fn weight(m: BlocksView) -> nat
    decreases m.dom().len(),
{
    if m.dom().len() == 0 { 0 } else {
        let k = m.dom().choose();
        m[k]@.len() + 96 + weight(m.remove(k))
    }
}

proof fn cut(m: BlocksView, k: u64)
    requires m.contains_key(k),
    ensures weight(m) == weight(m.remove(k)) + m[k]@.len() + 96,
    decreases m.dom().len(),
{
    let j = m.dom().choose();
    assert(m.dom().len() > 0);
    assert(m.contains_key(j));
    if j != k {
        cut(m.remove(j), k);
        cut(m.remove(k), j);
        assert(m.remove(j).remove(k) =~= m.remove(k).remove(j));
    }
}

pub open spec fn chunk_views(v: Seq<Vec<u8>>) -> Seq<Bytes> {
    v.map_values(|x: Vec<u8>| x@)
}

proof fn extend(pos: int, v: Seq<Vec<u8>>, x: Vec<u8>, obs: Set<Piece>, p: Piece)
    requires
        contiguous(pos,chunk_views(v),obs), sourced(obs,p.0,p.1),
        p.0 <= pos + span(chunk_views(v)) < p.0 + p.1.len(),
        x@ == p.1.skip(pos + span(chunk_views(v)) - p.0),
    ensures contiguous(pos,chunk_views(v.push(x)),obs), span(chunk_views(v.push(x))) == span(chunk_views(v)) + x@.len(),
{
    let xs = chunk_views(v.push(x));
    assert(xs.drop_last() =~= chunk_views(v));
    assert(xs.last() == x@);
    let at = pos + span(chunk_views(v));
    assert forall|i: int| 0 <= i < x@.len() implies seen_at(obs, at + i, #[trigger] x@[i]) by {
        assert(x@[i] == p.1[at - p.0 + i]);
        assert(seen_at(obs, p.0 + (at - p.0 + i), p.1[at - p.0 + i]));
    }
}

/// An observed piece is its own source.
proof fn whole(obs: Set<Piece>, p: Piece)
    requires obs.contains(p),
    ensures sourced(obs, p.0, p.1),
{
    assert forall|i: int| 0 <= i < p.1.len() implies seen_at(obs, p.0 + i, #[trigger] p.1[i]) by {
        assert(obs.contains(p) && p.1[p.0 + i - p.0] == p.1[i]);
    }
}

/// Sources stay valid as more is observed.
proof fn later(a: Set<Piece>, b: Set<Piece>, at: int, x: Bytes)
    requires a.subset_of(b), sourced(a, at, x),
    ensures sourced(b, at, x),
{
    assert forall|i: int| 0 <= i < x.len() implies seen_at(b, at + i, #[trigger] x[i]) by {
        assert(seen_at(a, at + i, x[i]));
        let p = choose|p: Piece| #[trigger] a.contains(p) && p.0 <= at + i < p.0 + p.1.len() && p.1[at + i - p.0] == x[i];
        assert(b.contains(p));
    }
}

/// What a segment after a gap adds to the budget: its tail beyond the copy
/// held at the same offset, or all of it and the overhead.
pub open spec fn growth(m: BlocksView, at: int, len: int) -> int {
    if m.contains_key(at as u64) {
        if len > m[at as u64]@.len() { len - m[at as u64]@.len() } else { 0 }
    } else { len + 96 }
}

/// Everything held stays held, at most extended: the bytes seen first win.
pub open spec fn held_first(m: BlocksView, n: BlocksView) -> bool {
    forall|k: u64| #[trigger] m.contains_key(k) ==> n.contains_key(k) && m[k]@.is_prefix_of(n[k]@)
}

/// The block at an offset reaches at least as far as a segment that starts there.
pub open spec fn held_to(m: BlocksView, at: int, len: int) -> bool {
    m.contains_key(at as u64) && m[at as u64]@.len() >= len
}

impl Endpoint {
    /// Held segments lie past the delivered bytes, so that `next - at` in `accept` stays small.
    pub open spec fn well(&self, obs: Set<Piece>) -> bool {
        &&& self.holds(obs)
        &&& forall|k:u64| #[trigger] self.pending@.contains_key(k) ==> k > self.next
    }
    pub open spec fn holds(&self, obs: Set<Piece>) -> bool {
        &&& btree_map_wf(&self.pending)
        &&& self.pending_bytes == weight(self.pending@)
        &&& self.pending_bytes <= 4194304
        &&& forall|k:u64| #[trigger] self.pending@.contains_key(k) ==>
            sourced(obs,k as int,self.pending@[k]@) && self.pending@[k]@.len() > 0
    }
    pub open spec fn view_at(&self, obs: Set<Piece>) -> Tcp {
        Tcp { pos: self.next as int, seq: self.next_seq, lost: self.lost, observed: obs }
    }
    pub fn new(seq: Option<u32>) -> (r: Self)
        ensures r.well(Set::empty()), State::Tcp(r.view_at(Set::empty())) == start(Kind::Tcp(seq)),
            r.size == 0, r.next == 0, r.next_seq == seq,
    {
        Self { next_seq: seq, next: 0, pending: BTreeMap::new(), pending_bytes: 0, lost: false, size: 0 }
    }

    pub(in crate::ports::pqsee) fn accept(&mut self, seq: u32, data: &[u8], Ghost(obs): Ghost<Set<Piece>>) -> (r: Vec<Vec<u8>>)
        requires old(self).well(obs), old(self).next <= 0x7fff_fffe_0000_0000int,
            0 < data.len() <= 0x7fff_ffffint,
        ensures ({
            let t = old(self).view_at(obs);
            let seen = observe(t,seq,data@);
            &&& self.well(seen)
            &&& self.size >= old(self).size && (self.next > old(self).next ==> self.size > 0)
            &&& tcp_step(t,self.view_at(seen),seq,data@,chunk_views(r@))
            &&& t.seq is Some && !t.lost && delta(seq,t.seq.unwrap()) > 0 ==> {
                let more = growth(old(self).pending@,t.pos + delta(seq,t.seq.unwrap()),data.len() as int);
                &&& self.lost == (old(self).pending_bytes + more > 4194304)
                &&& !self.lost ==> held_first(old(self).pending@,self.pending@)
                &&& !self.lost ==> held_to(self.pending@,t.pos + delta(seq,t.seq.unwrap()),data.len() as int)
            }
        }),
    {
        let ghost t = self.view_at(obs); let ghost original = data@;
        let ghost seen = observe(t,seq,data@);
        let Some(next_seq) = self.next_seq else {
            return Vec::new();
        };
        let wrapped = seq.wrapping_sub(next_seq);
        #[verifier::truncate]
        let signed = wrapped as i32;
        proof {
            let d = seq as int - next_seq as int;
            if seq < next_seq { assert(wrapped as int == d + 4294967296); }
            else { assert(wrapped as int == d); }
            if wrapped <= 2147483647 { assert(signed as int == wrapped as int); }
            else {
                assert((wrapped as i32) as i64 == wrapped as i64 - 4294967296i64)
                    by (bit_vector) requires wrapped > 2147483647u32;
            }
            assert(signed as int == delta(seq,next_seq));
        }
        let offset = self.next as i64 + signed as i64;
        let end = offset + data.len() as i64;
        let ghost piece = (offset as int,data@);
        proof {
            assert(offset as int == t.pos + delta(seq,next_seq));
            assert(seen.contains(piece));
            whole(seen,piece);
            assert forall|k:u64| #[trigger] self.pending@.contains_key(k) implies
                sourced(seen,k as int,self.pending@[k]@) && self.pending@[k]@.len() > 0 by {
                later(obs,seen,k as int,self.pending@[k]@);
            }
            assert(self.well(seen));
        }
        if end > 0 {
            self.size = self.size.max(end as u64);
        }
        if self.lost || end <= self.next as i64 {
            return Vec::new();
        }
        let (offset, data) = if offset < self.next as i64 {
            (self.next, &data[(self.next as i64 - offset) as usize..])
        } else {
            (offset as u64, data)
        };
        if offset > self.next {
            proof { assert(MAX_PENDING == 4194304) by (compute); assert(data@ == original); }
            // A longer copy of a held segment adds its tail; the held bytes win.
            let held = match self.pending.get(&offset) { Some(b) => Some(b.len()), None => None };
            let more = match held {
                Some(held) => if data.len() > held { data.len() - held } else { 0 },
                None => data.len() + SEGMENT_OVERHEAD,
            };
            proof {
                if self.pending@.contains_key(offset) { cut(self.pending@,offset); }
                assert(more == growth(self.pending@,offset as int,data@.len() as int));
            }
            if self.pending_bytes + more > MAX_PENDING {
                self.lost = true;
                self.pending.clear();
                self.pending_bytes = 0;
                proof { assert(self.pending@.dom().len() == 0); assert(self.well(seen)); }
            } else if more > 0 {
                let ghost was = self.pending@;
                let n = match held { Some(held) => held, None => 0 };
                self.pending_bytes += more;
                let mut block = match self.pending.remove(&offset) { Some(b) => b, None => Vec::new() };
                let ghost head = block@;
                block.extend_from_slice(&data[n..]);
                let ghost joined = block@;
                self.pending.insert(offset, block);
                proof {
                    cut(self.pending@,offset);
                    assert(self.pending@.remove(offset) =~= was.remove(offset));
                    assert(head.len() == n);
                    assert(joined =~= head + piece.1.skip(n as int));
                    assert forall|i:int| 0 <= i < joined.len() implies
                        seen_at(seen,offset as int + i,#[trigger] joined[i]) by {
                        if i < n {
                            assert(was.contains_key(offset));
                            assert(joined[i] == was[offset]@[i]);
                        } else { assert(joined[i] == piece.1[i]); }
                    }
                    assert(sourced(seen,offset as int,joined));
                    assert(self.pending_bytes == weight(self.pending@));
                    assert forall|k:u64| #[trigger] self.pending@.contains_key(k) implies
                        sourced(seen,k as int,self.pending@[k]@) && self.pending@[k]@.len() > 0 by {
                        if k != offset { assert(was.contains_key(k)); }
                    }
                    assert(self.well(seen));
                    assert forall|k:u64| #[trigger] was.contains_key(k) implies self.pending@.contains_key(k)
                        && was[k]@.is_prefix_of(self.pending@[k]@) by {
                        if k == offset { assert(was[k]@ =~= joined.take(n as int)); }
                    }
                }
            }
            proof {
                assert(self.well(seen));
                assert(self.next_seq == shifted(t.seq,0));
                assert(chunk_views(seq![]) =~= seq![]);
                assert(tcp_step(t,self.view_at(seen),seq,original,seq![]));
            }
            return Vec::new();
        }
        let mut chunks = Vec::new();
        let head = copy_bytes(data);
        proof {
            assert(head@ =~= piece.1.skip(t.pos-piece.0));
            extend(t.pos,chunks@,head,seen,piece);
        }
        chunks.push(head);
        self.advance(data.len());
        loop
            invariant
                self.size > 0, self.size >= old(self).size,
                forall|k:u64| #[trigger] self.pending@.contains_key(k) ==> k > t.pos,
                self.next + self.pending_bytes <= t.pos + 0x7fff_ffff + 4194304,
                self.holds(seen), !self.lost, !t.lost,
                t.seq == Some(next_seq), delta(seq,next_seq) <= 0,
                seen == observe(t,seq,original),
                contiguous(t.pos,chunk_views(chunks@),seen),
                self.next == t.pos + span(chunk_views(chunks@)),
                self.next_seq == shifted(t.seq,span(chunk_views(chunks@))),
                self.next + self.pending_bytes <= u64::MAX,
            ensures forall|k:u64| #[trigger] self.pending@.contains_key(k) ==> k > self.next,
            decreases self.pending@.dom().len(),
        {
            let Some(at) = first(&self.pending) else {
                proof {
                    assert forall|k:u64| #[trigger] self.pending@.contains_key(k) implies k > self.next by { cut(self.pending@,k); }
                }
                break
            };
            if at > self.next {
                break;
            }
            let ghost before = self.pending@;
            proof { cut(before,at); }
            let block = self.pending.remove(&at).expect("pending block");
            self.pending_bytes -= block.len() + SEGMENT_OVERHEAD;
            let skip = (self.next - at) as usize;
            if skip < block.len() {
                self.advance(block.len() - skip);
                let x = copy_bytes(&block[skip..]);
                proof {
                    assert(x@ =~= block@.skip(skip as int));
                    extend(t.pos,chunks@,x,seen,(at as int,block@));
                }
                chunks.push(x);
            }
        }
        chunks
    }

    fn advance(&mut self, len: usize)
        requires old(self).next + len <= u64::MAX, len <= u32::MAX,
        ensures self.next == old(self).next + len,
            self.next_seq == shifted(old(self).next_seq,len as int),
            *self == (Self { next: self.next, next_seq: self.next_seq, ..*old(self) }),
    {
        self.next += len as u64;
        self.next_seq = match self.next_seq {
            Some(s) => Some(s.wrapping_add(len as u32)), None => None,
        };
    }
}
} // verus!
