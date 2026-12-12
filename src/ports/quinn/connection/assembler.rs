// [port, seeded] quinn-proto `src/connection/assembler.rs` at the pin (third_party/quinn.lock), by scripts/port_seed_quinn.py.
use std::{
    cmp::{Ordering, max},
    collections::VecDeque,
    mem,
};

use crate::ports::quinn::shims::bytes::{Buf, Bytes, BytesMut};

use crate::ports::quinn::range_set::RangeSet;

use vstd::prelude::*;
use vstd::set_lib::{lemma_int_range, set_int_range};
use crate::protocol::Quic::endpoint as qe;
use crate::protocol::Quic::bytes::{lemma_store, lemma_mark}; // [port, Q4] moved to the spec
pub(crate) use crate::protocol::Quic::bytes::bytes_agree; // [port, Q4] premise D14, moved to the spec
use crate::ports::quinn::range_set::{rs_has, rs_set};

verus! {


broadcast use crate::ports::hash_wf::group_tables_wf; // [trusted, Verus 0.2026.12] see ports/hash_wf.rs
// ---- [port, Q2] the assembler's specification (own)
//
// The receive part sees the assembler through four functions of its state and `asm_wf`, its invariant. The
// invariant's core is that nothing is delivered twice. In unordered mode the bytes read plus the bytes buffered are
// at most the number of offsets received (`recvd`), all below `end`; in ordered mode a read starts at `bytes_read` and
// ends within a buffer, below `end`. Either way `bytes_read <= end` (`lemma_asm_read_le_end`).

/// The bytes the application has read (`bytes_read`), one past the largest offset inserted (`end`), and whether reads
/// are still ordered.
pub(super) closed spec fn asm_read(a: &Assembler) -> u64 {
    a.bytes_read
}

pub(super) closed spec fn asm_end(a: &Assembler) -> u64 {
    a.end
}

pub(super) closed spec fn asm_ordered(a: &Assembler) -> bool {
    a.state is Ordered
}

/// Nothing is buffered, so a read returns nothing (`clear`, a reset's state).
pub(super) closed spec fn asm_empty(a: &Assembler) -> bool {
    a.data@.len() == 0
}

/// The largest payload a frame arrives in (host contract: a decrypted packet's payload fits a UDP datagram).
pub(crate) open spec fn max_payload() -> nat {
    0x1_0000
}

/// What `allocated` stays within between calls. `insert` adds at most 2^32 (a frame's pieces, each charged the
/// whole payload) and defragments once `allocated` passes 5/2 of the unique bytes buffered (below 2^62) plus 2^15.
spec fn alloc_bound() -> nat {
    3 * 0x4000_0000_0000_0000
}

spec fn blen() -> spec_fn(Buffer) -> nat {
    |b: Buffer| b.bytes@.len()
}

spec fn balloc() -> spec_fn(Buffer) -> nat {
    |b: Buffer| b.allocation_size as nat
}

spec fn seq_sum(s: Seq<Buffer>, f: spec_fn(Buffer) -> nat) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        seq_sum(s.drop_last(), f) + f(s.last())
    }
}

/// One past a buffer's last offset.
spec fn bend(b: Buffer) -> int {
    b.offset + b.bytes@.len()
}

/// A buffer lies below `end`, holds no more than its allocation, and an unmerged one (a frame's payload, or part of
/// one) has an allocation below `max_payload()`.
spec fn buf_ok(b: Buffer, end: u64) -> bool {
    &&& bend(b) <= end
    &&& b.bytes@.len() <= b.allocation_size
    &&& !b.defragmented ==> b.allocation_size < max_payload()
}

/// The buffers in `s` are in offset order without overlap, all at or above `start`.
spec fn sorted_from(s: Seq<Buffer>, start: u64) -> bool {
    &&& forall|j: int| 0 <= j < s.len() ==> (#[trigger] s[j]).offset >= start
    &&& forall|j: int, k: int| 0 <= j < k < s.len() ==> bend(#[trigger] s[j]) <= (#[trigger] s[k]).offset
}

// ---- [port, Q3] the content view (coupling.md §8.10): what the buffers hold, against the spec's bytes received

/// The bytes `s`, at offset `off`, are `m`'s.
pub(crate) open spec fn bytes_hold(off: nat, s: Seq<u8>, m: Map<nat, u8>) -> bool {
    forall|k: nat| off <= k < off + s.len() ==> #[trigger] m.contains_key(k) && m[k] == s[k - off]
}

spec fn seq_holds(s: Seq<Buffer>, m: Map<nat, u8>) -> bool {
    forall|j: int| 0 <= j < s.len() ==> bytes_hold((#[trigger] s[j]).offset as nat, s[j].bytes@, m)
}

/// [port, Q3] Every byte buffered is `m`'s at its offset.
pub(super) closed spec fn asm_holds(a: &Assembler, m: Map<nat, u8>) -> bool {
    seq_holds(a.data@, m)
}

/// Two runs of bytes, one after the other, as one.
proof fn lemma_bytes_hold_append(off: nat, a: Seq<u8>, b: Seq<u8>, m: Map<nat, u8>)
    requires bytes_hold(off, a, m), bytes_hold(off + a.len(), b, m),
    ensures bytes_hold(off, a + b, m),
{
    assert forall|k: nat| off <= k < off + (a + b).len() implies #[trigger] m.contains_key(k)
        && m[k] == (a + b)[k - off] by {
        assert(m.contains_key(k));
        if k >= off + a.len() {
            assert(m[k] == b[k - (off + a.len())]);
            assert((a + b)[k - off] == b[k - (off + a.len())]);
        } else {
            assert(m[k] == a[k - off]);
            assert((a + b)[k - off] == a[k - off]);
        }
    }
}

/// A buffer trimmed of a prefix (`try_mark_defragment`) keeps its bytes at their offsets.
proof fn lemma_bytes_hold_trim(b0: Buffer, b1: Buffer, m: Map<nat, u8>)
    requires
        bytes_hold(b0.offset as nat, b0.bytes@, m), b1.offset >= b0.offset,
        b1.bytes@.len() > 0 ==> bend(b1) == bend(b0),
        forall|i: int| 0 <= i < b1.bytes@.len() ==> #[trigger] b1.bytes@[i] == b0.bytes@[i + (b1.offset - b0.offset)],
    ensures bytes_hold(b1.offset as nat, b1.bytes@, m),
{
    let off0 = b0.offset as nat;
    let off1 = b1.offset as nat;
    assert forall|k: nat| off1 <= k < off1 + b1.bytes@.len() implies #[trigger] m.contains_key(k)
        && m[k] == b1.bytes@[k - off1] by {
        assert(m.contains_key(k));
        assert(m[k] == b0.bytes@[k - off0]);
        assert(b1.bytes@[k - off1] == b0.bytes@[(k - off1) + (b1.offset - b0.offset)]);
    }
}

/// A sub-run of a run that holds holds at its own offset.
proof fn lemma_bytes_hold_sub(off: nat, s: Seq<u8>, lo: int, hi: int, m: Map<nat, u8>)
    requires bytes_hold(off, s, m), 0 <= lo <= hi <= s.len(),
    ensures bytes_hold((off + lo) as nat, s.subrange(lo, hi), m),
{
    let o2 = (off + lo) as nat;
    let t = s.subrange(lo, hi);
    assert forall|k: nat| o2 <= k < o2 + t.len() implies #[trigger] m.contains_key(k) && m[k] == t[k - o2] by {
        assert(m.contains_key(k));
        assert(m[k] == s[k - off]);
        assert(t[k - o2] == s[(k - o2) + lo]);
    }
}


/// Buffers that hold `m` hold it after a frame that agrees with it is stored.
proof fn lemma_holds_store(d: Seq<Buffer>, m: Map<nat, u8>, off: nat, s: Seq<u8>)
    requires seq_holds(d, m), bytes_agree(off, s, m),
    ensures seq_holds(d, qe::store(m, off, s, s.len())), bytes_hold(off, s, qe::store(m, off, s, s.len())),
{
    let m2 = qe::store(m, off, s, s.len());
    lemma_store(m, off, s, s.len());
    assert forall|j: int| 0 <= j < d.len() implies bytes_hold((#[trigger] d[j]).offset as nat, d[j].bytes@, m2) by {
        let o = d[j].offset as nat;
        assert(bytes_hold(o, d[j].bytes@, m));
        assert forall|k: nat| o <= k < o + d[j].bytes@.len() implies #[trigger] m2.contains_key(k)
            && m2[k] == d[j].bytes@[k - o] by {
            assert(m.contains_key(k));
            assert(m[k] == d[j].bytes@[k - o]);
            if off <= k < off + s.len() { assert(m2.contains_key(k)); assert(m[k] == s[k - off]); }
            else { assert(m2.contains_key(k)); }
        }
    }
    assert forall|k: nat| off <= k < off + s.len() implies #[trigger] m2.contains_key(k) && m2[k] == s[k - off] by {
        assert(m2.contains_key(k));
    }
}

// ---- [port, Q3] the delivered offsets (coupling.md §8.10, B)

/// Every offset of `b` is in `f`.
spec fn in_set(b: Buffer, f: Set<nat>) -> bool {
    forall|k: nat| b.offset <= k < bend(b) ==> #[trigger] f.contains(k)
}

/// Two buffers share no offset.
spec fn apart(a: Buffer, b: Buffer) -> bool {
    a.bytes@.len() == 0 || b.bytes@.len() == 0 || bend(a) <= b.offset || bend(b) <= a.offset
}

spec fn pairwise_apart(s: Seq<Buffer>) -> bool {
    forall|j: int, k: int| 0 <= j < s.len() && 0 <= k < s.len() && j != k ==> apart(#[trigger] s[j], #[trigger] s[k])
}

/// Unordered mode: the offsets of `m` received and not delivered.
spec fn free_set(m: Map<nat, u8>, recvd: RangeSet, d: Set<nat>) -> Set<nat> {
    m.dom().filter(|k: nat| rs_set(recvd@).contains(k as int) && !d.contains(k))
}

/// [port, Q3] The bytes buffered are `m`'s, and the offsets delivered (`d`) are apart from them: in ordered mode
/// every delivered offset lies below the read index; in unordered mode the buffers lie apart from each other, in
/// what was received and not delivered, and what was delivered was received.
pub(super) closed spec fn asm_dview(a: &Assembler, m: Map<nat, u8>, d: Set<nat>) -> bool {
    &&& seq_holds(a.data@, m)
    &&& match a.state {
        State::Ordered => forall|k: nat| #[trigger] d.contains(k) ==> k < a.bytes_read,
        State::Unordered { recvd } => {
            &&& seq_holds(a.data@, m.restrict(free_set(m, recvd, d)))
            &&& pairwise_apart(a.data@)
            &&& forall|k: nat| #[trigger] d.contains(k) ==> rs_set(recvd@).contains(k as int)
        },
    }
}

/// [port, Q3] The delivered view gives the content view.
pub(super) proof fn lemma_dview_holds(a: &Assembler, m: Map<nat, u8>, d: Set<nat>)
    requires asm_dview(a, m, d),
    ensures asm_holds(a, m),
{
}

/// [port, Q3] An empty, ordered assembler that read nothing: no byte buffered, nothing delivered.
pub(super) proof fn lemma_fresh_dview(a: &Assembler, m: Map<nat, u8>)
    requires asm_empty(a), asm_ordered(a), asm_read(a) == 0,
    ensures asm_dview(a, m, Set::<nat>::empty()),
{
}

/// A run that holds `m` and lies in `f` holds `m` restricted to `f`, and conversely.
proof fn lemma_hold_restrict(off: nat, s: Seq<u8>, m: Map<nat, u8>, f: Set<nat>)
    ensures
        bytes_hold(off, s, m.restrict(f)) ==> bytes_hold(off, s, m)
            && forall|k: nat| off <= k < off + s.len() ==> #[trigger] f.contains(k),
        bytes_hold(off, s, m) && (forall|k: nat| off <= k < off + s.len() ==> #[trigger] f.contains(k))
            ==> bytes_hold(off, s, m.restrict(f)),
{
    if bytes_hold(off, s, m.restrict(f)) {
        assert forall|k: nat| off <= k < off + s.len() implies #[trigger] m.contains_key(k) && m[k] == s[k - off] by {
            assert(m.restrict(f).contains_key(k));
        }
        assert forall|k: nat| off <= k < off + s.len() implies #[trigger] f.contains(k) by {
            assert(m.restrict(f).contains_key(k));
        }
    }
    if bytes_hold(off, s, m) && (forall|k: nat| off <= k < off + s.len() ==> #[trigger] f.contains(k)) {
        assert forall|k: nat| off <= k < off + s.len() implies #[trigger] m.restrict(f).contains_key(k)
            && m.restrict(f)[k] == s[k - off] by {
            assert(m.contains_key(k));
            assert(f.contains(k));
        }
    }
}

/// Buffers in offset order without overlap lie apart.
proof fn lemma_sorted_apart(s: Seq<Buffer>, start: u64)
    requires sorted_from(s, start),
    ensures pairwise_apart(s),
{
    assert forall|j: int, k: int| 0 <= j < s.len() && 0 <= k < s.len() && j != k implies apart(#[trigger] s[j], #[trigger] s[k]) by {
        if j < k { assert(bend(s[j]) <= s[k].offset); } else { assert(bend(s[k]) <= s[j].offset); }
    }
}

/// Unordered read, the front leaves: the chunk `[off, off + n)` at the front's start was received and not delivered,
/// and the other buffers (apart from the front) lie in what is still received and not delivered after it.
proof fn lemma_drop_front_view(d0: Seq<Buffer>, m: Map<nat, u8>, recvd: RangeSet, dlv: Set<nat>, n: nat)
    requires
        d0.len() > 0, seq_holds(d0, m.restrict(free_set(m, recvd, dlv))), pairwise_apart(d0),
        n <= d0[0].bytes@.len(),
    ensures
        forall|k: nat| (d0[0].offset as nat) <= k < (d0[0].offset as nat) + n ==> !#[trigger] dlv.contains(k),
        forall|k: nat| (d0[0].offset as nat) <= k < (d0[0].offset as nat) + n
            ==> #[trigger] rs_set(recvd@).contains(k as int),
        seq_holds(d0.drop_first(), m.restrict(free_set(m, recvd, qe::mark(dlv, d0[0].offset as nat, n)))),
        pairwise_apart(d0.drop_first()),
        forall|j: int| 0 <= j < d0.drop_first().len() ==> apart(d0[0], #[trigger] d0.drop_first()[j]),
{
    let off = d0[0].offset as nat;
    let dlv2 = qe::mark(dlv, off, n);
    let f = free_set(m, recvd, dlv);
    let f2 = free_set(m, recvd, dlv2);
    let d1 = d0.drop_first();
    lemma_mark(dlv, off, n);
    assert(bytes_hold(off, d0[0].bytes@, m.restrict(f)));
    lemma_hold_restrict(off, d0[0].bytes@, m, f);
    assert forall|k: nat| (d0[0].offset as nat) <= k < (d0[0].offset as nat) + n implies !#[trigger] dlv.contains(k) by {
        assert(f.contains(k));
    }
    assert forall|k: nat| (d0[0].offset as nat) <= k < (d0[0].offset as nat) + n
        implies #[trigger] rs_set(recvd@).contains(k as int) by {
        assert(f.contains(k));
    }
    assert forall|j: int| 0 <= j < d1.len() implies bytes_hold((#[trigger] d1[j]).offset as nat, d1[j].bytes@,
        m.restrict(f2)) by {
        assert(d1[j] == d0[j + 1]);
        assert(apart(d0[0], d0[j + 1]));
        let b = d1[j];
        assert(bytes_hold(b.offset as nat, b.bytes@, m.restrict(f)));
        lemma_hold_restrict(b.offset as nat, b.bytes@, m, f);
        assert forall|k: nat| b.offset <= k < b.offset + b.bytes@.len() implies #[trigger] f2.contains(k) by {
            assert(f.contains(k));
            assert(!dlv.contains(k));
            // `b` lies apart from the front, so `k` is outside the chunk
            assert(!(off <= k && k < off + n)) by {
                if d0[0].bytes@.len() == 0 { assert(n == 0); }
                else if bend(d0[0]) <= b.offset { assert(off + n <= bend(d0[0])); }
                else { assert(bend(b) <= d0[0].offset); }
            }
            assert(!dlv2.contains(k));
            assert(m.contains_key(k));
        }
        lemma_hold_restrict(b.offset as nat, b.bytes@, m, f2);
    }
    assert forall|j: int, k: int| 0 <= j < d1.len() && 0 <= k < d1.len() && j != k
        implies apart(#[trigger] d1[j], #[trigger] d1[k]) by {
        assert(d1[j] == d0[j + 1] && d1[k] == d0[k + 1]);
        assert(apart(d0[j + 1], d0[k + 1]));
    }
    assert forall|j: int| 0 <= j < d1.len() implies apart(d0[0], #[trigger] d1[j]) by {
        assert(d1[j] == d0[j + 1]);
        assert(apart(d0[0], d0[j + 1]));
    }
}

/// Unordered read, the front's remainder `rem` (inside the front, past the chunk) goes back.
proof fn lemma_insert_rem_view(d1: Seq<Buffer>, d2: Seq<Buffer>, front: Buffer, rem: Buffer, m: Map<nat, u8>,
    f: Set<nat>)
    requires
        seq_holds(d1, m.restrict(f)), pairwise_apart(d1),
        forall|j: int| 0 <= j < d1.len() ==> apart(front, #[trigger] d1[j]),
        rem.offset >= front.offset, bend(rem) <= bend(front),
        bytes_hold(rem.offset as nat, rem.bytes@, m.restrict(f)),
        exists|i: int| 0 <= i <= d1.len() && d2 == d1.insert(i, rem),
    ensures seq_holds(d2, m.restrict(f)), pairwise_apart(d2),
{
    let i = choose|i: int| 0 <= i <= d1.len() && d2 == d1.insert(i, rem);
    lemma_seq_holds_inserted(d1, d2, rem, m.restrict(f));
    assert forall|j: int, k: int| 0 <= j < d2.len() && 0 <= k < d2.len() && j != k
        implies apart(#[trigger] d2[j], #[trigger] d2[k]) by {
        if j != i && k != i {
            let jj = if j < i { j } else { j - 1 };
            let kk = if k < i { k } else { k - 1 };
            assert(d2[j] == d1[jj] && d2[k] == d1[kk]);
            assert(apart(d1[jj], d1[kk]));
        } else if j == i {
            let kk = if k < i { k } else { k - 1 };
            assert(d2[k] == d1[kk]);
            assert(apart(front, d1[kk]));
        } else {
            let jj = if j < i { j } else { j - 1 };
            assert(d2[j] == d1[jj]);
            assert(apart(front, d1[jj]));
        }
    }
}

/// Every offset of `b` was received before (`u`) or lies below `o` (an unordered insert's pieces so far).
spec fn before_or_in(b: Buffer, u: Set<int>, o: u64) -> bool {
    forall|k: nat| b.offset <= k < bend(b) ==> #[trigger] u.contains(k as int) || k < o
}

/// A gap of `m0` lies outside its set.
proof fn lemma_gap_not_in(u: Set<int>, m0: Map<u64, u64>, b: u64, c: u64)
    requires u == rs_set(m0), forall|y: u64| b <= y && y < c ==> !#[trigger] rs_has(m0, y),
    ensures forall|k: nat| b <= k < c ==> !#[trigger] u.contains(k as int),
{
    assert forall|k: nat| b <= k < c implies !#[trigger] u.contains(k as int) by {
        if u.contains(k as int) {
            let kk = choose|kk: u64| #[trigger] m0.contains_key(kk) && kk <= k && k < m0[kk];
            assert(rs_has(m0, k as u64));
        }
    }
}

/// A piece in a gap, at or past `o`, lies apart from a buffer received before or below `o`.
proof fn lemma_gap_apart(p: Buffer, b: Buffer, u: Set<int>, o: u64)
    requires
        before_or_in(b, u, o), p.offset >= o,
        forall|k: nat| p.offset <= k < bend(p) ==> !#[trigger] u.contains(k as int),
    ensures apart(p, b),
{
    if !apart(p, b) {
        let k: nat = if p.offset >= b.offset { p.offset as nat } else { b.offset as nat };
        assert(b.offset <= k < bend(b));
        assert(p.offset <= k < bend(p));
        assert(!u.contains(k as int));
        assert(u.contains(k as int) || k < o);
    }
}

/// A buffer apart from every buffer of `d0`, inserted.
proof fn lemma_insert_apart(d0: Seq<Buffer>, d1: Seq<Buffer>, b: Buffer)
    requires
        pairwise_apart(d0), forall|j: int| 0 <= j < d0.len() ==> apart(b, #[trigger] d0[j]),
        exists|i: int| 0 <= i <= d0.len() && d1 == d0.insert(i, b),
    ensures pairwise_apart(d1),
{
    let i = choose|i: int| 0 <= i <= d0.len() && d1 == d0.insert(i, b);
    assert forall|j: int, k: int| 0 <= j < d1.len() && 0 <= k < d1.len() && j != k
        implies apart(#[trigger] d1[j], #[trigger] d1[k]) by {
        if j != i && k != i {
            let jj = if j < i { j } else { j - 1 };
            let kk = if k < i { k } else { k - 1 };
            assert(d1[j] == d0[jj] && d1[k] == d0[kk]);
            assert(apart(d0[jj], d0[kk]));
        } else if j == i {
            let kk = if k < i { k } else { k - 1 };
            assert(d1[k] == d0[kk]);
            assert(apart(b, d0[kk]));
        } else {
            let jj = if j < i { j } else { j - 1 };
            assert(d1[j] == d0[jj]);
            assert(apart(b, d0[jj]));
        }
    }
}

/// The pieces' bound moves on: a buffer received before or below `o0` is so below `o1 >= o0`, and so is a piece
/// that ends by `o1`.
proof fn lemma_before_insert(d0: Seq<Buffer>, d1: Seq<Buffer>, p: Option<Buffer>, u: Set<int>, o0: u64, o1: u64)
    requires
        forall|j: int| 0 <= j < d0.len() ==> before_or_in(#[trigger] d0[j], u, o0), o0 <= o1,
        match p {
            Some(b) => bend(b) <= o1 && exists|i: int| 0 <= i <= d0.len() && d1 == d0.insert(i, b),
            None => d1 == d0,
        },
    ensures forall|j: int| 0 <= j < d1.len() ==> before_or_in(#[trigger] d1[j], u, o1),
{
    assert forall|j: int| 0 <= j < d1.len() implies before_or_in(#[trigger] d1[j], u, o1) by {
        match p {
            Some(b) => {
                let i = choose|i: int| 0 <= i <= d0.len() && d1 == d0.insert(i, b);
                if j == i {
                    assert(d1[j] == b);
                } else {
                    let jj = if j < i { j } else { j - 1 };
                    assert(d1[j] == d0[jj]);
                    assert(before_or_in(d0[jj], u, o0));
                    assert forall|k: nat| d1[j].offset <= k < bend(d1[j]) implies #[trigger] u.contains(k as int) || k < o1 by {
                        assert(u.contains(k as int) || k < o0);
                    }
                }
            },
            None => {
                assert(before_or_in(d0[j], u, o0));
                assert forall|k: nat| d1[j].offset <= k < bend(d1[j]) implies #[trigger] u.contains(k as int) || k < o1 by {
                    assert(u.contains(k as int) || k < o0);
                }
            },
        }
    }
}

proof fn lemma_seq_holds_push(d: Seq<Buffer>, b: Buffer, m: Map<nat, u8>)
    requires seq_holds(d, m), bytes_hold(b.offset as nat, b.bytes@, m),
    ensures seq_holds(d.push(b), m),
{
    assert forall|j: int| 0 <= j < d.push(b).len() implies
        bytes_hold((#[trigger] d.push(b)[j]).offset as nat, d.push(b)[j].bytes@, m) by {
        if j < d.len() { assert(d.push(b)[j] == d[j]); }
    }
}

proof fn lemma_seq_holds_inserted(d0: Seq<Buffer>, d1: Seq<Buffer>, b: Buffer, m: Map<nat, u8>)
    requires
        exists|i: int| 0 <= i <= d0.len() && d1 == d0.insert(i, b),
        seq_holds(d0, m), bytes_hold(b.offset as nat, b.bytes@, m),
    ensures seq_holds(d1, m),
{
    let i = choose|i: int| 0 <= i <= d0.len() && d1 == d0.insert(i, b);
    assert forall|j: int| 0 <= j < d1.len() implies bytes_hold((#[trigger] d1[j]).offset as nat, d1[j].bytes@, m) by {
        if j < i { assert(d1[j] == d0[j]); } else if j > i { assert(d1[j] == d0[j - 1]); }
    }
}

proof fn lemma_seq_holds_empty(d: Seq<Buffer>, m: Map<nat, u8>)
    requires d.len() == 0,
    ensures seq_holds(d, m),
{
}

/// Unordered mode: `recvd` holds the offsets received, all below `end`, and they are at least the bytes read plus
/// the bytes buffered (a byte is buffered once, and leaves the buffers when it is read).
spec fn unordered_ok(recvd: RangeSet, read: u64, end: u64, buffered: nat) -> bool {
    &&& recvd.wf()
    &&& rs_set(recvd@).subset_of(set_int_range(0, end as int))
    &&& read + buffered <= rs_set(recvd@).len()
}

/// The counters and buffers agree, everything lies below `end` (a `VarInt`), and in unordered mode `unordered_ok`.
spec fn bufs_ok(a: &Assembler) -> bool {
    &&& a.end < 0x4000_0000_0000_0000
    &&& a.bytes_read <= a.end
    &&& a.buffered == seq_sum(a.data@, blen())
    &&& a.allocated == seq_sum(a.data@, balloc())
    &&& forall|j: int| 0 <= j < a.data@.len() ==> buf_ok(#[trigger] a.data@[j], a.end)
    &&& a.state matches State::Unordered { recvd } ==> unordered_ok(recvd, a.bytes_read, a.end, seq_sum(a.data@, blen()))
}

pub(super) closed spec fn asm_wf(a: &Assembler) -> bool {
    &&& bufs_ok(a)
    &&& a.allocated <= alloc_bound()
}

/// Nothing is delivered twice, so the bytes read never exceed the bytes received.
pub(super) broadcast proof fn lemma_asm_read_le_end(a: &Assembler)
    requires asm_wf(a),
    ensures #[trigger] asm_read(a) <= asm_end(a),
{
}

// ---- [port, Q2] lemmas (own)

/// What `defragment`'s first pass leaves of `b0`: at or past `start`, no longer than `b0`, and a merged buffer's
/// allocation is its length.
spec fn trimmed(b: Buffer, b0: Buffer, start: u64, end: u64) -> bool {
    &&& b.offset >= start
    &&& buf_ok(b, end)
    &&& b.bytes@.len() <= b0.bytes@.len()
    &&& b.defragmented ==> b.allocation_size == b.bytes@.len()
}

/// What `defragment` outputs: merged buffers at or past `start`.
spec fn merged(b: Buffer, start: u64, end: u64) -> bool {
    &&& b.offset >= start
    &&& buf_ok(b, end)
    &&& b.defragmented && b.allocation_size == b.bytes@.len()
}

/// The offset of the next unprocessed buffer (`end` past the last).
spec fn next_offset(s: Seq<Buffer>, i: int, end: u64) -> int {
    if i < s.len() { s[i].offset as int } else { end as int }
}

proof fn lemma_next_offset(s: Seq<Buffer>, i: int, end: u64)
    requires
        0 <= i < s.len(),
        forall|j: int| 0 <= j < s.len() ==> bend(#[trigger] s[j]) <= end,
        forall|j: int, k: int| 0 <= j < k < s.len() ==> bend(#[trigger] s[j]) <= (#[trigger] s[k]).offset,
    ensures next_offset(s, i, end) <= bend(s[i]) <= next_offset(s, i + 1, end),
{
    if i + 1 < s.len() { assert(bend(s[i]) <= s[i + 1].offset); }
}

proof fn lemma_push_merged(s0: Seq<Buffer>, x: Buffer, start: u64, end: u64)
    requires
        forall|j: int| 0 <= j < s0.len() ==> merged(#[trigger] s0[j], start, end),
        sorted_from(s0, start),
        merged(x, start, end),
        s0.len() > 0 ==> bend(s0.last()) <= x.offset,
    ensures
        forall|j: int| 0 <= j < s0.push(x).len() ==> merged(#[trigger] s0.push(x)[j], start, end),
        sorted_from(s0.push(x), start),
{
    let s1 = s0.push(x);
    assert forall|j: int| 0 <= j < s1.len() implies merged(#[trigger] s1[j], start, end) by {
        if j < s0.len() { assert(s1[j] == s0[j]); }
    }
    assert forall|j: int, k: int| 0 <= j < k < s1.len() implies bend(#[trigger] s1[j]) <= (#[trigger] s1[k]).offset by {
        assert(s1[j] == s0[j]);
        if k < s0.len() {
            assert(s1[k] == s0[k]);
        } else if j < s0.len() - 1 {
            assert(bend(s0[j]) <= s0[s0.len() - 1].offset);
            assert(merged(s0[s0.len() - 1], start, end));
        }
    }
}

proof fn lemma_sum_push(s: Seq<Buffer>, b: Buffer, f: spec_fn(Buffer) -> nat)
    ensures seq_sum(s.push(b), f) == seq_sum(s, f) + f(b),
{
    assert(s.push(b).drop_last() =~= s);
}

proof fn lemma_sum_insert(s: Seq<Buffer>, i: int, b: Buffer, f: spec_fn(Buffer) -> nat)
    requires 0 <= i <= s.len(),
    ensures seq_sum(s.insert(i, b), f) == seq_sum(s, f) + f(b),
    decreases s.len(),
{
    if i == s.len() {
        assert(s.insert(i, b) =~= s.push(b));
        lemma_sum_push(s, b, f);
    } else {
        let s1 = s.drop_last();
        lemma_sum_insert(s1, i, b, f);
        assert(s.insert(i, b) =~= s1.insert(i, b).push(s.last()));
        lemma_sum_push(s1.insert(i, b), s.last(), f);
    }
}

proof fn lemma_sum_first(s: Seq<Buffer>, f: spec_fn(Buffer) -> nat)
    ensures s.len() > 0 ==> seq_sum(s, f) == f(s[0]) + seq_sum(s.subrange(1, s.len() as int), f),
{
    if s.len() > 0 {
        assert(s =~= s.subrange(1, s.len() as int).insert(0, s[0]));
        lemma_sum_insert(s.subrange(1, s.len() as int), 0, s[0], f);
    }
}

proof fn lemma_sum_prefix(s: Seq<Buffer>, i: int, f: spec_fn(Buffer) -> nat)
    requires 0 <= i < s.len(),
    ensures seq_sum(s.subrange(0, i + 1), f) == seq_sum(s.subrange(0, i), f) + f(s[i]),
{
    assert(s.subrange(0, i + 1).drop_last() =~= s.subrange(0, i));
}

proof fn lemma_sum_le(s: Seq<Buffer>)
    requires forall|j: int| 0 <= j < s.len() ==> (#[trigger] s[j]).bytes@.len() <= s[j].allocation_size,
    ensures seq_sum(s, blen()) <= seq_sum(s, balloc()),
    decreases s.len(),
{
    if s.len() > 0 {
        assert(s.last() == s[s.len() - 1]);
        lemma_sum_le(s.drop_last());
    }
}

proof fn lemma_sum_merged(s: Seq<Buffer>)
    requires forall|j: int| 0 <= j < s.len() ==> (#[trigger] s[j]).bytes@.len() == s[j].allocation_size,
    ensures seq_sum(s, blen()) == seq_sum(s, balloc()),
    decreases s.len(),
{
    if s.len() > 0 {
        assert(s.last() == s[s.len() - 1]);
        lemma_sum_merged(s.drop_last());
    }
}

proof fn lemma_sum_pointwise(s: Seq<Buffer>, t: Seq<Buffer>)
    requires s.len() == t.len(), forall|j: int| 0 <= j < s.len() ==> (#[trigger] s[j]).bytes@.len() <= t[j].bytes@.len(),
    ensures seq_sum(s, blen()) <= seq_sum(t, blen()),
    decreases s.len(),
{
    if s.len() > 0 {
        assert(s.last() == s[s.len() - 1] && t.last() == t[t.len() - 1]);
        lemma_sum_pointwise(s.drop_last(), t.drop_last());
    }
}

/// `d1` is `d0` with `b` inserted: the sums grow by `b`'s, and every buffer is still below `end`.
proof fn lemma_inserted(d0: Seq<Buffer>, d1: Seq<Buffer>, b: Buffer, end: u64)
    requires
        exists|i: int| 0 <= i <= d0.len() && d1 == d0.insert(i, b),
        buf_ok(b, end), forall|j: int| 0 <= j < d0.len() ==> buf_ok(#[trigger] d0[j], end),
    ensures
        forall|j: int| 0 <= j < d1.len() ==> buf_ok(#[trigger] d1[j], end),
        seq_sum(d1, blen()) == seq_sum(d0, blen()) + b.bytes@.len(),
        seq_sum(d1, balloc()) == seq_sum(d0, balloc()) + b.allocation_size,
{
    let i = choose|i: int| 0 <= i <= d0.len() && d1 == d0.insert(i, b);
    lemma_sum_insert(d0, i, b, blen());
    lemma_sum_insert(d0, i, b, balloc());
    assert forall|j: int| 0 <= j < d1.len() implies buf_ok(#[trigger] d1[j], end) by {
        if j < i { assert(d1[j] == d0[j]); } else if j > i { assert(d1[j] == d0[j - 1]); }
    }
}

proof fn lemma_mul_step(x: int, dx: int, a: int)
    requires x >= 0, dx >= 1, a >= 0,
    ensures x * a + a <= (x + dx) * a,
{
    assert(x * a + a <= (x + dx) * a) by (nonlinear_arith) requires x >= 0, dx >= 1, a >= 0;
}

proof fn lemma_mul_mono(x: int, y: int, a: int)
    requires 0 <= x <= y, a >= 0,
    ensures x * a <= y * a,
{
    assert(x * a <= y * a) by (nonlinear_arith) requires 0 <= x <= y, a >= 0;
}

proof fn lemma_mul_bound(x: int, a: int)
    requires 0 <= x <= max_payload(), 0 <= a < max_payload(),
    ensures x * a <= 0x1_0000_0000,
{
    assert(x * a <= 0x1_0000 * 0x1_0000) by (nonlinear_arith) requires 0 <= x <= 0x1_0000, 0 <= a < 0x1_0000;
}

/// `rs_set` after an insert of `s..e` into `r1` (`RangeSet::insert`'s postcondition).
proof fn lemma_rs_set_insert(r1: RangeSet, r2: RangeSet, s: u64, e: u64)
    requires forall|y: u64| #[trigger] r2.has(y) == (r1.has(y) || (s <= y && y < e)),
    ensures rs_set(r2@) =~= rs_set(r1@).union(set_int_range(s as int, e as int)),
{
    assert forall|y: int| rs_set(r2@).contains(y) == #[trigger] rs_set(r1@).union(set_int_range(s as int, e as int)).contains(y) by {
        if 0 <= y <= u64::MAX {
            assert(r2.has(y as u64) == (r1.has(y as u64) || (s <= y as u64 && (y as u64) < e)));
            if r2.has(y as u64) { let k = choose|k: u64| #[trigger] r2@.contains_key(k) && k <= y as u64 && (y as u64) < r2@[k]; }
            if r1.has(y as u64) { let k = choose|k: u64| #[trigger] r1@.contains_key(k) && k <= y as u64 && (y as u64) < r1@[k]; }
            if rs_set(r2@).contains(y) { let k = choose|k: u64| #[trigger] r2@.contains_key(k) && k <= y && y < r2@[k]; }
            if rs_set(r1@).contains(y) { let k = choose|k: u64| #[trigger] r1@.contains_key(k) && k <= y && y < r1@[k]; }
        }
    }
}

/// `rs_set` after `replace_finish` (the starting set `m0` with `s..e`).
proof fn lemma_rs_set_replaced(r2: RangeSet, m0: Map<u64, u64>, s: u64, e: u64)
    requires forall|y: u64| #[trigger] r2.has(y) == (rs_has(m0, y) || (s <= y && y < e)),
    ensures rs_set(r2@) =~= rs_set(m0).union(set_int_range(s as int, e as int)),
{
    assert forall|y: int| rs_set(r2@).contains(y) == #[trigger] rs_set(m0).union(set_int_range(s as int, e as int)).contains(y) by {
        if 0 <= y <= u64::MAX {
            assert(r2.has(y as u64) == (rs_has(m0, y as u64) || (s <= y as u64 && (y as u64) < e)));
            if r2.has(y as u64) { let k = choose|k: u64| #[trigger] r2@.contains_key(k) && k <= y as u64 && (y as u64) < r2@[k]; }
            if rs_has(m0, y as u64) { let k = choose|k: u64| #[trigger] m0.contains_key(k) && k <= y as u64 && (y as u64) < m0[k]; }
            if rs_set(r2@).contains(y) { let k = choose|k: u64| #[trigger] r2@.contains_key(k) && k <= y && y < r2@[k]; }
            if rs_set(m0).contains(y) { let k = choose|k: u64| #[trigger] m0.contains_key(k) && k <= y && y < m0[k]; }
        }
    }
}

/// Adding `a..b` past everything in `u` (which lies below `lo <= a`) adds `b - a` values, all below `b`.
proof fn lemma_union_disjoint_range(u: Set<int>, lo: int, a: int, b: int)
    requires u.subset_of(set_int_range(0, lo)), 0 <= lo <= a <= b,
    ensures
        u.union(set_int_range(a, b)).len() == u.len() + (b - a),
        u.union(set_int_range(a, b)).subset_of(set_int_range(0, b)),
{
    lemma_int_range(a, b);
    vstd::set_lib::lemma_set_disjoint_lens(u, set_int_range(a, b));
}

/// `|u ∪ r| = |u| + |r \ u|`.
proof fn lemma_union_len(u: Set<int>, r: Set<int>)
    ensures u.union(r).len() == u.len() + r.difference(u).len(),
{
    assert(u.union(r) =~= u.union(r.difference(u)));
    vstd::set_lib::lemma_set_disjoint_lens(u, r.difference(u));
}

/// A set below `e` has at most `e` values.
proof fn lemma_subset_len(u: Set<int>, e: int)
    requires u.subset_of(set_int_range(0, e)), e >= 0,
    ensures u.len() <= e,
{
    lemma_int_range(0, e);
    vstd::set_lib::lemma_len_subset(u, set_int_range(0, e));
}

proof fn lemma_range_subset(u: Set<int>, e1: int, e2: int)
    requires u.subset_of(set_int_range(0, e1)), e1 <= e2,
    ensures u.subset_of(set_int_range(0, e2)),
{
}

/// The gap count grows by `c - b` over `b..c` when nothing there is in the set.
proof fn lemma_gap_free(u: Set<int>, a: int, b: int, c: int, m0: Map<u64, u64>)
    requires u == rs_set(m0), 0 <= a <= b <= c <= u64::MAX, forall|y: u64| b <= y && y < c ==> !#[trigger] rs_has(m0, y),
    ensures set_int_range(a, c).difference(u).len() == set_int_range(a, b).difference(u).len() + (c - b),
{
    assert forall|y: int| b <= y < c implies !u.contains(y) by {
        if u.contains(y) {
            let k = choose|k: u64| #[trigger] m0.contains_key(k) && k <= y && y < m0[k];
            assert(rs_has(m0, y as u64));
        }
    }
    assert(set_int_range(a, c).difference(u) =~= set_int_range(a, b).difference(u).union(set_int_range(b, c)));
    lemma_int_range(b, c);
    vstd::set_lib::lemma_set_disjoint_lens(set_int_range(a, b).difference(u), set_int_range(b, c));
}

/// The gap count stays over `b..c` when everything there is in the set.
proof fn lemma_gap_full(u: Set<int>, a: int, b: int, c: int, m0: Map<u64, u64>)
    requires u == rs_set(m0), 0 <= a <= b <= c <= u64::MAX, forall|y: u64| b <= y && y < c ==> #[trigger] rs_has(m0, y),
    ensures set_int_range(a, c).difference(u) == set_int_range(a, b).difference(u),
{
    assert forall|y: int| b <= y < c implies u.contains(y) by {
        assert(rs_has(m0, y as u64));
        let k = choose|k: u64| #[trigger] m0.contains_key(k) && k <= y as u64 && (y as u64) < m0[k];
    }
    assert(set_int_range(a, c).difference(u) =~= set_int_range(a, b).difference(u));
}

/// Helper to assemble unordered stream frames into an ordered stream
#[derive(Debug, Default)]
pub(super) struct Assembler {
    state: State,
    /// Buffered chunks, in `Buffer::cmp` order
    data: VecDeque<Buffer>,
    /// Total number of buffered bytes, including duplicates in ordered mode.
    buffered: usize,
    /// Estimated number of allocated bytes, will never be less than `buffered`.
    allocated: usize,
    /// Number of bytes read by the application. When only ordered reads have been used, this is the
    /// length of the contiguous prefix of the stream which has been consumed by the application,
    /// aka the stream offset.
    bytes_read: u64,
    end: u64,
}

impl Assembler {
    // [port, QT4] `Self::default()` (the derived `Default`): trusted for this specification
    #[verifier::external_body]
    pub(super) fn new() -> (r: Self)
        ensures asm_read(&r) == 0, asm_end(&r) == 0, asm_ordered(&r), asm_empty(&r), asm_wf(&r),
    {
        Self::default()
    }

    /// Reset to the initial state
    // [port, QT4] `mem::take` and `Self::default()` (the derived `Default`): trusted for this specification
    #[verifier::external_body]
    pub(super) fn reinit(&mut self)
        ensures asm_read(self) == 0, asm_end(self) == 0, asm_ordered(self), asm_empty(self), asm_wf(self),
    {
        let old_data = mem::take(&mut self.data);
        *self = Self::default();
        self.data = old_data;
        self.data.clear();
    }

    pub(super) fn ensure_ordering(&mut self, ordered: bool,
        Ghost(m): Ghost<Map<nat, u8>>, // [port, Q3, ghost] the content view's map
        Ghost(dlv): Ghost<Set<nat>>, // [port, Q3, ghost] the offsets delivered
    ) -> (r: Result<(), IllegalOrderedRead>)
        requires asm_wf(old(self)),
        ensures
            asm_wf(self),
            asm_holds(old(self), m) ==> asm_holds(self, m), // [port, Q3]
            asm_dview(old(self), m, dlv) ==> asm_dview(self, m, dlv), // [port, Q3]
            asm_read(self) == asm_read(old(self)), asm_end(self) == asm_end(old(self)),
            r is Err <==> ordered && !asm_ordered(old(self)),
            asm_ordered(self) == (asm_ordered(old(self)) && ordered), asm_empty(old(self)) ==> asm_empty(self),
    {
        if ordered && !self.state.is_ordered() {
            return Err(IllegalOrderedRead);
        } else if !ordered && self.state.is_ordered() {
            // Enter unordered mode
            if !self.data.is_empty() {
                self.defragment(self.bytes_read, Ghost(m));
            }
            let ghost br = self.bytes_read;
            let ghost d = self.data@;
            proof { lemma_int_range(0, br as int); }
            let mut recvd = RangeSet::new();
            let ghost r_empty = recvd;
            recvd.insert(0..self.bytes_read);
            proof {
                lemma_rs_set_insert(r_empty, recvd, 0, br);
                assert(rs_set(Map::<u64, u64>::empty()) =~= Set::<int>::empty());
                assert(rs_set(recvd@) =~= set_int_range(0, br as int));
                assert(seq_sum(d.subrange(0, 0), blen()) == 0);
                assert(set_int_range(0, br as int).difference(Set::<int>::empty()) =~= set_int_range(0, br as int));
                assert(d.subrange(0, 0) =~= Seq::<Buffer>::empty());
            }
            // [port, QT6] `for chunk in &self.data { .. }` -> the same traversal by index
            for i in 0..self.data.len()
                invariant
                    asm_wf(self), self.data@ == d, self.bytes_read == br, self.state is Ordered,
                    sorted_from(d, br), br <= self.end,
                    recvd.wf(),
                    // every offset in `recvd` lies below the next buffer, which no earlier one reaches
                    rs_set(recvd@).subset_of(set_int_range(0, if i == 0 { br as int } else { bend(d[i - 1]) })),
                    i > 0 ==> bend(d[i - 1]) >= br,
                    rs_set(recvd@).len() == br + seq_sum(d.subrange(0, i as int), blen()),
                    // [port, Q3] what was read, and the buffers so far, are in `recvd`
                    set_int_range(0, br as int).subset_of(rs_set(recvd@)),
                    forall|j: int| 0 <= j < i ==> set_int_range((#[trigger] d[j]).offset as int, bend(d[j])).subset_of(rs_set(recvd@)),
            {
                let ghost m = recvd@;
                let ghost r_before = recvd;
                let ghost lo = if i == 0 { br as int } else { bend(d[i - 1]) };
                let chunk = &self.data[i];
                proof {
                    assert(buf_ok(d[i as int], self.end));
                    if i > 0 { assert(bend(d[i - 1]) <= d[i as int].offset); }
                    assert(d[i as int].offset >= br);
                }
                recvd.insert(chunk.offset..chunk.end());
                proof {
                    lemma_rs_set_insert(r_before, recvd, chunk.offset, bend(*chunk) as u64);
                    lemma_union_disjoint_range(rs_set(m), lo, chunk.offset as int, bend(*chunk));
                    lemma_sum_prefix(d, i as int, blen());
                    assert forall|j: int| 0 <= j < i + 1 implies set_int_range((#[trigger] d[j]).offset as int, bend(d[j]))
                        .subset_of(rs_set(recvd@)) by {
                        if j < i { assert(set_int_range(d[j].offset as int, bend(d[j])).subset_of(rs_set(r_before@))); }
                    }
                }
            }
            proof {
                assert(d.subrange(0, d.len() as int) =~= d);
                let e = if d.len() == 0 { br as int } else { bend(d[d.len() - 1]) };
                assert(e <= self.end) by { if d.len() > 0 { assert(buf_ok(d[d.len() - 1], self.end)); } }
                lemma_range_subset(rs_set(recvd@), e, self.end as int);
            }
            let ghost rv = recvd;
            self.state = State::Unordered { recvd };
            // [port, Q3] the buffers (sorted past the read index) are received and not delivered
            proof {
                if asm_dview(old(self), m, dlv) {
                    lemma_sorted_apart(d, br);
                    let f = free_set(m, rv, dlv);
                    assert forall|j: int| 0 <= j < d.len() implies bytes_hold((#[trigger] d[j]).offset as nat,
                        d[j].bytes@, m.restrict(f)) by {
                        let b = d[j];
                        assert(bytes_hold(b.offset as nat, b.bytes@, m));
                        assert(set_int_range(b.offset as int, bend(b)).subset_of(rs_set(rv@)));
                        assert forall|k: nat| b.offset <= k < b.offset + b.bytes@.len() implies #[trigger] f.contains(k) by {
                            assert(m.contains_key(k));
                            assert(set_int_range(b.offset as int, bend(b)).contains(k as int));
                            assert(b.offset >= br);
                        }
                        lemma_hold_restrict(b.offset as nat, b.bytes@, m, f);
                    }
                    assert forall|k: nat| #[trigger] dlv.contains(k) implies rs_set(rv@).contains(k as int) by {
                        assert(set_int_range(0, br as int).contains(k as int));
                    }
                }
            }
        }
        Ok(())
    }

    /// Get the the next chunk
    pub(super) fn read(&mut self, max_length: usize, ordered: bool,
        Ghost(m): Ghost<Map<nat, u8>>, // [port, Q3, ghost] the content view's map
        Ghost(dlv): Ghost<Set<nat>>, // [port, Q3, ghost] the offsets delivered
    ) -> (r: Option<Chunk>)
        requires asm_wf(old(self)), ordered == asm_ordered(old(self)),
        ensures
            asm_wf(self),
            asm_end(self) == asm_end(old(self)), asm_ordered(self) == asm_ordered(old(self)),
            match r {
                Some(c) => c.bytes@.len() <= max_length && asm_read(self) == asm_read(old(self)) + c.bytes@.len(),
                None => asm_read(self) == asm_read(old(self)),
            },
            asm_empty(old(self)) ==> r is None && asm_empty(self),
            // [port, Q3] the chunk read is `m`'s bytes at its offsets, and what stays buffered still is
            asm_holds(old(self), m) ==> asm_holds(self, m)
                && (r matches Some(c) ==> bytes_hold(c.offset as nat, c.bytes@, m)),
            // [port, Q3] the chunk was not delivered (ordered: it starts at the read index), and is now
            asm_dview(old(self), m, dlv) ==> match r {
                Some(c) => (forall|k: nat| c.offset <= k < c.offset + c.bytes@.len() ==> !#[trigger] dlv.contains(k))
                    && (ordered ==> c.offset == asm_read(old(self)))
                    && asm_dview(self, m, qe::mark(dlv, c.offset as nat, c.bytes@.len())),
                None => asm_dview(self, m, dlv),
            },
    {
        while ordered && self.data.front()?.end() <= self.bytes_read
            invariant
                asm_wf(self), ordered == asm_ordered(self),
                self.bytes_read == old(self).bytes_read, self.end == old(self).end, self.state == old(self).state,
                asm_empty(old(self)) ==> asm_empty(self),
                asm_holds(old(self), m) ==> seq_holds(self.data@, m), // [port, Q3]
                asm_dview(old(self), m, dlv) ==> asm_dview(self, m, dlv), // [port, Q3]
            decreases self.data@.len(),
        {
            // Next buffer ends before the current read index
            let ghost d0 = self.data@;
            proof { lemma_sum_first(d0, blen()); lemma_sum_first(d0, balloc()); }
            let front = self.data.pop_front().unwrap();
            self.buffered -= front.bytes.len();
            self.allocated -= front.allocation_size;
            proof {
                assert(self.data@ =~= d0.subrange(1, d0.len() as int));
                if asm_holds(old(self), m) {
                    assert forall|j: int| 0 <= j < self.data@.len()
                        implies bytes_hold((#[trigger] self.data@[j]).offset as nat, self.data@[j].bytes@, m) by {
                        assert(self.data@[j] == d0[j + 1]);
                    }
                }
            }
        }

        if ordered && self.data.front()?.offset > self.bytes_read {
            // Next buffer starts after the current read index
            return None;
        }

        let ghost d0 = self.data@;
        proof {
            lemma_sum_first(d0, blen());
            lemma_sum_first(d0, balloc());
            if d0.len() > 0 { assert(buf_ok(d0[0], self.end)); }
        }
        let mut front = self.data.pop_front()?;
        let ghost d1 = self.data@;
        let ghost f0 = front;
        let ghost holds = asm_holds(old(self), m); // [port, Q3, ghost]
        let ghost dv = asm_dview(old(self), m, dlv); // [port, Q3, ghost]
        let ghost mut rem_opt: Option<Buffer> = None; // [port, Q3, ghost] the front's remainder, reinserted
        proof {
            assert(d1 =~= d0.subrange(1, d0.len() as int));
            assert forall|j: int| 0 <= j < d1.len() implies buf_ok(#[trigger] d1[j], self.end) by {
                assert(d1[j] == d0[j + 1]);
            }
            if holds {
                assert(bytes_hold(f0.offset as nat, f0.bytes@, m));
                assert forall|j: int| 0 <= j < d1.len()
                    implies bytes_hold((#[trigger] d1[j]).offset as nat, d1[j].bytes@, m) by {
                    assert(d1[j] == d0[j + 1]);
                }
            }
        }
        // [port, T3, let chain] `if c && let p = e { .. }` -> `if c { if let p = e { .. } }` (no else)
        if ordered {
            if let Some(skip) = self.bytes_read.checked_sub(front.offset) {
                // Advance front to the slice of useful data
                front.bytes.advance(skip as usize);
                front.offset = self.bytes_read;
                self.buffered -= skip as usize;
            }
        }
        proof {
            if holds {
                // [port, Q3] the front, trimmed or not, holds its bytes
                if front != f0 {
                    let lo = front.offset - f0.offset;
                    assert(front.bytes@ =~= f0.bytes@.subrange(lo, f0.bytes@.len() as int));
                    lemma_bytes_hold_sub(f0.offset as nat, f0.bytes@, lo, f0.bytes@.len() as int, m);
                    assert((f0.offset as nat + lo) as nat == front.offset as nat);
                }
                assert(bytes_hold(front.offset as nat, front.bytes@, m));
            }
            // the front starts at the read index in ordered mode
            assert(ordered ==> front.offset == self.bytes_read && bend(front) == bend(f0));
            assert(buf_ok(front, self.end));
            assert(self.buffered == seq_sum(d1, blen()) + front.bytes@.len());
            assert(self.allocated == seq_sum(d1, balloc()) + front.allocation_size);
        }

        let chunk = if max_length < front.bytes.len() {
            // Take a prefix of the front buffer and reinsert the remainder
            let ghost fb = front;
            let chunk = Chunk::new(front.offset, front.bytes.split_to(max_length));
            front.offset += max_length as u64;
            proof {
                if holds {
                    lemma_bytes_hold_sub(fb.offset as nat, fb.bytes@, 0, max_length as int, m);
                    lemma_bytes_hold_sub(fb.offset as nat, fb.bytes@, max_length as int, fb.bytes@.len() as int, m);
                }
            }
            // [port, T9-call] `self.data.iter().take_while(|other| **other < front).count()`: a forward (below)
            let idx = count_before(&self.data, &front);
            proof {
                lemma_sum_insert(d1, idx as int, front, blen());
                lemma_sum_insert(d1, idx as int, front, balloc());
            }
            self.data.insert(idx, front);
            proof {
                assert forall|j: int| 0 <= j < self.data@.len() implies buf_ok(#[trigger] self.data@[j], self.end) by {
                    if j < idx { assert(self.data@[j] == d1[j]); } else if j > idx { assert(self.data@[j] == d1[j - 1]); }
                }
                if holds { lemma_seq_holds_inserted(d1, self.data@, front, m); }
                rem_opt = Some(front);
            }
            chunk
        } else {
            // Take the entirety of the front buffer
            self.allocated -= front.allocation_size;
            Chunk::new(front.offset, front.bytes)
        };

        proof {
            if let State::Unordered { recvd } = &self.state {
                lemma_subset_len(rs_set(recvd@), self.end as int);
            }
        }
        self.bytes_read += chunk.bytes.len() as u64;
        self.buffered -= chunk.bytes.len();
        // [port, Q3] the delivered view after the chunk
        proof {
            if dv {
                let n = chunk.bytes@.len();
                let off = chunk.offset as nat;
                let dlv2 = qe::mark(dlv, off, n);
                lemma_mark(dlv, off, n);
                if !ordered {
                    match &self.state {
                        State::Unordered { recvd } => {
                            let recvd = *recvd;
                            assert(d0[0] == f0 && f0.offset == chunk.offset);
                            lemma_drop_front_view(d0, m, recvd, dlv, n);
                            assert(d1 == d0.drop_first());
                            let f2 = free_set(m, recvd, dlv2);
                            if let Some(rem) = rem_opt {
                                // the remainder lies in the front, past the chunk
                                let ff = free_set(m, recvd, dlv);
                                assert(bytes_hold(f0.offset as nat, f0.bytes@, m.restrict(ff)));
                                lemma_hold_restrict(f0.offset as nat, f0.bytes@, m, ff);
                                assert(bytes_hold(rem.offset as nat, rem.bytes@, m));
                                assert forall|k: nat| rem.offset <= k < rem.offset + rem.bytes@.len()
                                    implies #[trigger] f2.contains(k) by {
                                    assert(ff.contains(k));
                                    assert(m.contains_key(k));
                                }
                                lemma_hold_restrict(rem.offset as nat, rem.bytes@, m, f2);
                                lemma_insert_rem_view(d1, self.data@, f0, rem, m, f2);
                            } else {
                                assert(self.data@ == d1);
                            }
                            assert forall|k: nat| #[trigger] dlv2.contains(k) implies rs_set(recvd@).contains(k as int) by {
                                if !dlv.contains(k) {
                                    assert(off <= k < off + n);
                                    assert(rs_set(recvd@).contains(k as int));
                                }
                            }
                        },
                        _ => {},
                    }
                }
            }
        }
        Some(chunk)
    }

    /// Copy fragmented chunk data to new chunks backed by a single buffer
    ///
    /// This makes sure we're not unnecessarily holding on to many larger allocations.
    /// We merge contiguous chunks in the process of doing so. Bytes before `start`
    /// are treated as already delivered and discarded.
    fn defragment(&mut self, start: u64, Ghost(m): Ghost<Map<nat, u8>>) // [port, Q3, ghost] the content view's map
        requires
            old(self).end < 0x4000_0000_0000_0000, start <= old(self).end,
            old(self).buffered == seq_sum(old(self).data@, blen()),
            old(self).allocated == seq_sum(old(self).data@, balloc()),
            forall|j: int| 0 <= j < old(self).data@.len() ==> buf_ok(#[trigger] old(self).data@[j], old(self).end),
        ensures
            self.state == old(self).state, self.bytes_read == old(self).bytes_read, self.end == old(self).end,
            self.buffered == seq_sum(self.data@, blen()), self.allocated == seq_sum(self.data@, balloc()),
            self.allocated == self.buffered, self.buffered + start <= self.end,
            forall|j: int| 0 <= j < self.data@.len() ==> buf_ok(#[trigger] self.data@[j], self.end),
            sorted_from(self.data@, start),
            seq_sum(self.data@, blen()) <= seq_sum(old(self).data@, blen()),
            // [port, Q3] merging keeps every byte at its offset
            seq_holds(old(self).data@, m) ==> seq_holds(self.data@, m),
    {
        let ghost end = self.end;
        // Chunks smaller than min_chunk_size are merged regardless of fragmentation
        let min_chunk_size = max(self.buffered.div_ceil(MAX_CHUNKS), MIN_RETAINED_CHUNK_SIZE);
        // [port, T9-call] `mem::take(&mut self.data)`: a forward (below)
        let mut buffers = take_data(&mut self.data);
        let ghost b0 = buffers@;
        self.buffered = 0;
        let mut fragmented_buffered = 0;
        let mut offset = start;
        proof { assert(b0.subrange(0, 0) =~= Seq::<Buffer>::empty()); }
        // [port, QT6] `for chunk in &mut buffers { .. }` -> the same traversal by index
        for i in it: 0..buffers.len()
            invariant
                it.seq().len() == b0.len(),
                self.state == old(self).state, self.bytes_read == old(self).bytes_read, self.end == end,
                self.data@.len() == 0, end < 0x4000_0000_0000_0000,
                buffers@.len() == b0.len(), start <= offset <= end,
                forall|j: int| i <= j < b0.len() ==> #[trigger] buffers@[j] == b0[j],
                forall|j: int| 0 <= j < b0.len() ==> buf_ok(#[trigger] b0[j], end),
                // the buffers before `i` are trimmed: past `start`, in order, below `offset`
                forall|j: int| 0 <= j < i ==> trimmed(#[trigger] buffers@[j], b0[j], start, end),
                forall|j: int, k: int| 0 <= j < k < i ==> bend(#[trigger] buffers@[j]) <= (#[trigger] buffers@[k]).offset,
                forall|j: int| 0 <= j < i ==> bend(#[trigger] buffers@[j]) <= offset,
                self.buffered == seq_sum(buffers@.subrange(0, i as int), blen()),
                self.buffered + start <= offset,
                fragmented_buffered <= self.buffered,
                // [port, Q3]
                b0 == old(self).data@,
                seq_holds(old(self).data@, m) ==> forall|j: int| 0 <= j < i
                    ==> bytes_hold((#[trigger] buffers@[j]).offset as nat, buffers@[j].bytes@, m),
        {
            let ghost bi = buffers@;
            let chunk = &mut buffers[i];
            chunk.try_mark_defragment(offset);
            let size = chunk.bytes.len();
            offset = chunk.offset + size as u64;
            self.buffered += size;
            if !chunk.defragmented || size < min_chunk_size {
                fragmented_buffered += size;
            }
            proof {
                assert(buffers@ =~= bi.update(i as int, buffers@[i as int]));
                assert(buffers@.subrange(0, i as int) =~= bi.subrange(0, i as int));
                lemma_sum_prefix(buffers@, i as int, blen());
                if seq_holds(old(self).data@, m) {
                    // the trimmed buffer keeps its bytes at their offsets
                    let c0 = bi[i as int];
                    let c1 = buffers@[i as int];
                    assert(bytes_hold(c0.offset as nat, c0.bytes@, m));
                    lemma_bytes_hold_trim(c0, c1, m);
                    assert forall|j: int| 0 <= j < i + 1
                        implies bytes_hold((#[trigger] buffers@[j]).offset as nat, buffers@[j].bytes@, m) by {
                        if j < i { assert(buffers@[j] == bi[j]); } else { assert(buffers@[j] == c1); }
                    }
                }
            }
        }
        let ghost b1 = buffers@;
        proof {
            assert(b1.subrange(0, b1.len() as int) =~= b1);
            assert(Seq::<Buffer>::empty().len() == 0);
            assert(self.data@ =~= Seq::<Buffer>::empty());
        }
        self.allocated = self.buffered;
        self.data.reserve(buffers.len());
        let mut buffer = BytesMut::with_capacity(fragmented_buffered);
        let mut offset = 0;
        let ghost mut gi: int = 0;
        // [port, QT6] `for chunk in buffers { .. }` -> the same traversal by `pop_front` (what `VecDeque`'s
        // `IntoIter::next` is)
        while let Some(chunk) = buffers.pop_front()
            invariant
                self.state == old(self).state, self.bytes_read == old(self).bytes_read, self.end == end,
                end < 0x4000_0000_0000_0000, start <= end,
                0 <= gi <= b1.len(), buffers@ == b1.subrange(gi, b1.len() as int),
                forall|j: int| 0 <= j < b1.len() ==> trimmed(#[trigger] b1[j], b0[j], start, end),
                forall|j: int, k: int| 0 <= j < k < b1.len() ==> bend(#[trigger] b1[j]) <= (#[trigger] b1[k]).offset,
                self.buffered == seq_sum(b1, blen()), self.allocated == self.buffered,
                // the output so far: merged, in order past `start`, below what is pending in `buffer`
                forall|j: int| 0 <= j < self.data@.len() ==> merged(#[trigger] self.data@[j], start, end),
                sorted_from(self.data@, start),
                seq_sum(self.data@, blen()) + buffer@.len() == seq_sum(b1.subrange(0, gi), blen()),
                buffer@.len() > 0 ==> start <= offset as int && offset as int + buffer@.len() <= next_offset(b1, gi, end)
                    && (self.data@.len() > 0 ==> bend(self.data@.last()) <= offset as int),
                buffer@.len() == 0 ==> (self.data@.len() > 0 ==> bend(self.data@.last()) <= next_offset(b1, gi, end)),
                // [port, Q3] the output and the pending run hold their bytes at their offsets
                seq_holds(old(self).data@, m) ==> seq_holds(b1, m) && seq_holds(self.data@, m)
                    && bytes_hold(offset as nat, buffer@, m),
            ensures
                self.state == old(self).state, self.bytes_read == old(self).bytes_read, self.end == end,
                end < 0x4000_0000_0000_0000, start <= end,
                0 <= gi <= b1.len(), buffers@ == b1.subrange(gi, b1.len() as int),
                forall|j: int| 0 <= j < b1.len() ==> trimmed(#[trigger] b1[j], b0[j], start, end),
                forall|j: int, k: int| 0 <= j < k < b1.len() ==> bend(#[trigger] b1[j]) <= (#[trigger] b1[k]).offset,
                self.buffered == seq_sum(b1, blen()), self.allocated == self.buffered,
                // the output so far: merged, in order past `start`, below what is pending in `buffer`
                forall|j: int| 0 <= j < self.data@.len() ==> merged(#[trigger] self.data@[j], start, end),
                sorted_from(self.data@, start),
                seq_sum(self.data@, blen()) + buffer@.len() == seq_sum(b1.subrange(0, gi), blen()),
                buffer@.len() > 0 ==> start <= offset as int && offset as int + buffer@.len() <= next_offset(b1, gi, end)
                    && (self.data@.len() > 0 ==> bend(self.data@.last()) <= offset as int),
                buffer@.len() == 0 ==> (self.data@.len() > 0 ==> bend(self.data@.last()) <= next_offset(b1, gi, end)),
                buffers@.len() == 0, gi == b1.len(),
                seq_holds(old(self).data@, m) ==> seq_holds(b1, m) && seq_holds(self.data@, m)
                    && bytes_hold(offset as nat, buffer@, m),
            decreases buffers@.len(),
        {
            let ghost out0 = self.data@;
            proof {
                assert(chunk == b1[gi]);
                lemma_sum_prefix(b1, gi, blen());
                lemma_next_offset(b1, gi, end);
                gi = gi + 1;
                assert(buffers@ =~= b1.subrange(gi, b1.len() as int));
            }
            let ghost holds = seq_holds(old(self).data@, m); // [port, Q3, ghost]
            proof { if holds { assert(bytes_hold(chunk.offset as nat, chunk.bytes@, m)); } }
            // bytes might be empty after try_mark_defragment
            if chunk.bytes.is_empty() {
                continue;
            }
            if chunk.defragmented && chunk.bytes.len() >= min_chunk_size {
                // The accumulated chunk starts before this one, so it goes first
                if !buffer.is_empty() {
                    self.data
                        .push_back(Buffer::new_defragmented(offset, buffer.split().freeze()));
                    proof {
                        lemma_push_merged(out0, self.data@.last(), start, end); lemma_sum_push(out0, self.data@.last(), blen());
                        if holds { lemma_seq_holds_push(out0, self.data@.last(), m); }
                    }
                }
                let ghost out1 = self.data@;
                offset = chunk.end();
                self.data.push_back(chunk);
                proof {
                    lemma_push_merged(out1, self.data@.last(), start, end); lemma_sum_push(out1, self.data@.last(), blen());
                    if holds { lemma_seq_holds_push(out1, self.data@.last(), m); }
                }
                continue;
            }
            // Overlap is resolved by try_mark_defragment
            if chunk.offset != offset + (buffer.len() as u64) {
                if !buffer.is_empty() {
                    self.data
                        .push_back(Buffer::new_defragmented(offset, buffer.split().freeze()));
                    proof {
                        lemma_push_merged(out0, self.data@.last(), start, end); lemma_sum_push(out0, self.data@.last(), blen());
                        if holds { lemma_seq_holds_push(out0, self.data@.last(), m); }
                    }
                }
                offset = chunk.offset;
            }
            let ghost pend = buffer@;
            buffer.extend_from_slice(&chunk.bytes);
            proof { if holds { lemma_bytes_hold_append(offset as nat, pend, chunk.bytes@, m); } }
        }
        if !buffer.is_empty() {
            let ghost out0 = self.data@;
            self.data
                .push_back(Buffer::new_defragmented(offset, buffer.split().freeze()));
            proof {
                lemma_push_merged(out0, self.data@.last(), start, end); lemma_sum_push(out0, self.data@.last(), blen());
                if seq_holds(old(self).data@, m) { lemma_seq_holds_push(out0, self.data@.last(), m); }
            }
        }
        proof {
            assert(b1.subrange(0, b1.len() as int) =~= b1);
            lemma_sum_merged(self.data@);
            lemma_sum_pointwise(b1, b0);
        }
    }

    // Note: If a packet contains many frames from the same stream, the estimated over-allocation
    // will be much higher because we are counting the same allocation multiple times.
    pub(super) fn insert(
        &mut self,
        mut offset: u64,
        mut bytes: Bytes,
        allocation_size: usize,
        Ghost(m): Ghost<Map<nat, u8>>, // [port, Q3, ghost] the content view's map
        Ghost(dlv): Ghost<Set<nat>>, // [port, Q3, ghost] the offsets delivered
    ) -> (r: Result<(), TooManyChunks>)
        requires
            asm_wf(old(self)),
            offset + bytes@.len() < 0x4000_0000_0000_0000,
            // host contract: the payload a frame arrived in, which holds it, fits a datagram
            bytes@.len() <= allocation_size < max_payload(),
        ensures
            asm_wf(self),
            asm_read(self) == asm_read(old(self)), asm_ordered(self) == asm_ordered(old(self)),
            asm_end(self) == (if asm_end(old(self)) >= offset + bytes@.len() { asm_end(old(self)) } else {
                (offset + bytes@.len()) as u64 }),
            // [port, Q3] the buffers hold the spec's bytes after the frame is stored (given D14)
            asm_holds(old(self), m) && bytes_agree(offset as nat, bytes@, m)
                ==> asm_holds(self, qe::store(m, offset as nat, bytes@, bytes@.len())),
            // [port, Q3] and the delivered view: a frame adds only gaps of what was received
            asm_dview(old(self), m, dlv) && bytes_agree(offset as nat, bytes@, m)
                ==> asm_dview(self, qe::store(m, offset as nat, bytes@, bytes@.len()), dlv),
    {
        debug_assert!(
            bytes.len() <= allocation_size,
            "allocation_size less than bytes.len(): {:?} < {:?}",
            allocation_size,
            bytes.len()
        );
        let ghost r0 = offset..(offset + bytes@.len()) as u64;
        let ghost a0 = self.allocated;
        let ghost data0 = self.data@;
        // [port, Q3, ghost] the map after the frame is stored
        let ghost m2 = qe::store(m, offset as nat, bytes@, bytes@.len());
        let ghost live = asm_holds(old(self), m) && bytes_agree(offset as nat, bytes@, m);
        proof { if live { lemma_holds_store(self.data@, m, offset as nat, bytes@); } }
        // [port, Q3, ghost] the delivered view: in unordered mode, the final free set (`ff`) and the gap bound
        let ghost live_d = asm_dview(old(self), m, dlv) && bytes_agree(offset as nat, bytes@, m);
        let ghost ost = old(self).state;
        let ghost unord = ost is Unordered;
        let ghost mut u0g: Set<int> = Set::empty();
        let ghost mut m0g: Map<u64, u64> = Map::empty();
        let ghost mut ffg: Set<nat> = Set::empty();
        proof { lemma_sum_le(self.data@); }
        self.end = self.end.max(offset + bytes.len() as u64);
        proof {
            assert forall|j: int| 0 <= j < self.data@.len() implies buf_ok(#[trigger] self.data@[j], self.end) by {
                assert(buf_ok(self.data@[j], old(self).end));
            }
        }
        // the bytes the buffers hold beyond `data0`, and what they may add to `allocated` (the pieces so far)
        let ghost mut added: nat = 0;
        if let State::Unordered { recvd } = &mut self.state {
            let ghost m0 = recvd@;
            let ghost u0 = rs_set(m0);
            let ghost ff = m2.dom().filter(|k: nat| (u0.contains(k as int) || (r0.start <= k && k < r0.end))
                && !dlv.contains(k));
            proof {
                u0g = u0; m0g = m0; ffg = ff;
                assert forall|k: nat| #[trigger] ff.contains(k) <==> m2.contains_key(k)
                    && (u0.contains(k as int) || (r0.start <= k && k < r0.end)) && !dlv.contains(k) by {}
                if live_d {
                    match ost {
                        State::Unordered { recvd: orv } => {
                            assert(orv@ == m0);
                            let f0 = free_set(m, orv, dlv);
                            assert forall|j: int| 0 <= j < self.data@.len() implies bytes_hold(
                                (#[trigger] self.data@[j]).offset as nat, self.data@[j].bytes@, m2.restrict(ff))
                                && before_or_in(self.data@[j], u0, offset) by {
                                let b = self.data@[j];
                                assert(bytes_hold(b.offset as nat, b.bytes@, m.restrict(f0)));
                                lemma_hold_restrict(b.offset as nat, b.bytes@, m, f0);
                                assert(bytes_hold(b.offset as nat, b.bytes@, m2));
                                assert forall|k: nat| b.offset <= k < b.offset + b.bytes@.len()
                                    implies #[trigger] ff.contains(k) by {
                                    assert(f0.contains(k));
                                    assert(m2.contains_key(k));
                                }
                                lemma_hold_restrict(b.offset as nat, b.bytes@, m2, ff);
                                assert forall|k: nat| b.offset <= k < bend(b) implies #[trigger] u0.contains(k as int) || k < offset by {
                                    assert(f0.contains(k));
                                }
                            }
                            assert forall|k: nat| #[trigger] dlv.contains(k) implies u0.contains(k as int) by {}
                        },
                        _ => {},
                    }
                }
            }
            // Discard duplicate data
            // [port, QT3] `for d in recvd.replace(r) { .. }` -> the iterator's `next` and `Drop` called explicitly:
            // `replace_next` until `None`, then `replace_finish` (where the `for` loop dropped the iterator)
            let mut replace = recvd.replace(offset..offset + bytes.len() as u64);
            proof {
                assert(set_int_range(r0.start as int, r0.start as int).difference(u0) =~= Set::<int>::empty());
                lemma_sum_le(self.data@);
            }
            while let Some(duplicate) = recvd.replace_next(&mut replace)
                invariant
                    replace.ok(recvd@), replace.seen_ok(recvd@), replace.m0@ == m0, replace.r0@ == r0,
                    recvd.tree_wf(),
                    u0 == rs_set(m0), r0.end - r0.start <= allocation_size,
                    replace.seen@ == offset, offset + bytes@.len() == r0.end, r0.start <= offset,
                    r0.end <= self.end, self.end < 0x4000_0000_0000_0000,
                    bytes@.len() <= allocation_size < max_payload(),
                    self.buffered == seq_sum(self.data@, blen()), self.allocated == seq_sum(self.data@, balloc()),
                    self.buffered <= self.allocated,
                    forall|j: int| 0 <= j < self.data@.len() ==> buf_ok(#[trigger] self.data@[j], self.end),
                    seq_sum(self.data@, blen()) == seq_sum(data0, blen()) + added,
                    self.bytes_read == old(self).bytes_read,
                    added == set_int_range(r0.start as int, offset as int).difference(u0).len(),
                    self.allocated <= a0 + (offset - r0.start) * allocation_size,
                    a0 <= alloc_bound(),
                    live ==> seq_holds(self.data@, m2) && bytes_hold(offset as nat, bytes@, m2),
                    live_d ==> seq_holds(self.data@, m2.restrict(ff)) && pairwise_apart(self.data@)
                        && (forall|j: int| 0 <= j < self.data@.len() ==> before_or_in(#[trigger] self.data@[j], u0, offset))
                        && (forall|k: nat| #[trigger] dlv.contains(k) ==> u0.contains(k as int)),
                    live_d ==> live,
                    forall|k: nat| #[trigger] ff.contains(k) <==> m2.contains_key(k)
                        && (u0.contains(k as int) || (r0.start <= k && k < r0.end)) && !dlv.contains(k),
                ensures
                    replace.ok(recvd@), replace.seen_ok(recvd@), replace.m0@ == m0, replace.r0@ == r0,
                    recvd.tree_wf(),
                    u0 == rs_set(m0), r0.end - r0.start <= allocation_size,
                    replace.seen@ == offset, offset + bytes@.len() == r0.end, r0.start <= offset,
                    r0.end <= self.end, self.end < 0x4000_0000_0000_0000,
                    bytes@.len() <= allocation_size < max_payload(),
                    self.buffered == seq_sum(self.data@, blen()), self.allocated == seq_sum(self.data@, balloc()),
                    self.buffered <= self.allocated,
                    forall|j: int| 0 <= j < self.data@.len() ==> buf_ok(#[trigger] self.data@[j], self.end),
                    seq_sum(self.data@, blen()) == seq_sum(data0, blen()) + added,
                    self.bytes_read == old(self).bytes_read,
                    added == set_int_range(r0.start as int, offset as int).difference(u0).len(),
                    self.allocated <= a0 + (offset - r0.start) * allocation_size,
                    a0 <= alloc_bound(),
                    live ==> seq_holds(self.data@, m2) && bytes_hold(offset as nat, bytes@, m2),
                    live_d ==> seq_holds(self.data@, m2.restrict(ff)) && pairwise_apart(self.data@)
                        && (forall|j: int| 0 <= j < self.data@.len() ==> before_or_in(#[trigger] self.data@[j], u0, offset))
                        && (forall|k: nat| #[trigger] dlv.contains(k) ==> u0.contains(k as int)),
                    live_d ==> live,
                    forall|k: nat| #[trigger] ff.contains(k) <==> m2.contains_key(k)
                        && (u0.contains(k as int) || (r0.start <= k && k < r0.end)) && !dlv.contains(k),
                    forall|y: u64| offset <= y && y < r0.end ==> !#[trigger] rs_has(m0, y),
                decreases recvd@.dom().len() + (if replace.pred is Some { 1int } else { 0int }),
            {
                proof { recvd.lemma_finite(); }
                let ghost off0 = offset;
                let ghost bb0 = bytes@;
                proof { lemma_gap_free(u0, r0.start as int, off0 as int, duplicate.start as int, m0); }
                if duplicate.start > offset {
                    let ghost d0 = self.data@;
                    proof {
                        lemma_mul_step(off0 - r0.start, duplicate.start - off0, allocation_size as int);
                        lemma_mul_bound(duplicate.start - r0.start, allocation_size as int);
                    }
                    let buffer = Buffer::new(
                        offset,
                        bytes.split_to((duplicate.start - offset) as usize),
                        allocation_size,
                    );
                    self.buffered += buffer.bytes.len();
                    self.allocated += buffer.allocation_size;
                    insert_ordered(&mut self.data, buffer);
                    proof {
                        if live {
                            let dd = (duplicate.start - off0) as int;
                            lemma_bytes_hold_sub(off0 as nat, bb0, 0, dd, m2);
                            lemma_seq_holds_inserted(d0, self.data@, buffer, m2);
                            if live_d {
                                // the piece is a gap: received now, not delivered, apart from every buffer
                                let p = buffer;
                                assert((off0 as nat + 0) as nat == p.offset as nat);
                                assert(bytes_hold(p.offset as nat, p.bytes@, m2));
                                lemma_gap_not_in(u0, m0, off0, duplicate.start);
                                assert(p.offset + p.bytes@.len() <= r0.end);
                                assert forall|k: nat| p.offset <= k < p.offset + p.bytes@.len()
                                    implies #[trigger] ff.contains(k) by {
                                    assert(!u0.contains(k as int));
                                    assert(!dlv.contains(k));
                                    assert(m2.contains_key(k));
                                    assert(r0.start <= k && k < r0.end);
                                    assert(m2.dom().contains(k));
                                }
                                lemma_hold_restrict(p.offset as nat, p.bytes@, m2, ff);
                                assert forall|j: int| 0 <= j < d0.len() implies apart(p, #[trigger] d0[j]) by {
                                    lemma_gap_apart(p, d0[j], u0, off0);
                                }
                                lemma_insert_apart(d0, self.data@, p);
                                lemma_seq_holds_inserted(d0, self.data@, p, m2.restrict(ff));
                                lemma_before_insert(d0, self.data@, Some(p), u0, off0, duplicate.start);
                            }
                            lemma_bytes_hold_sub(off0 as nat, bb0, dd, bb0.len() as int, m2);
                            assert((off0 as nat + dd) as nat == duplicate.start as nat);
                        }
                    }
                    proof {
                        lemma_inserted(d0, self.data@, buffer, self.end);
                        added = added + (duplicate.start - off0) as nat;
                    }
                    offset = duplicate.start;
                }
                let ghost bb1 = bytes@;
                let ghost o1 = offset;
                let ghost dmid = self.data@;
                bytes.advance((duplicate.end - offset) as usize);
                offset = duplicate.end;
                proof { if live_d { lemma_before_insert(dmid, self.data@, None, u0, o1, offset); } }
                proof {
                    if live {
                        let dd = (duplicate.end - o1) as int;
                        lemma_bytes_hold_sub(o1 as nat, bb1, dd, bb1.len() as int, m2);
                        assert((o1 as nat + dd) as nat == offset as nat);
                    }
                }
                proof {
                    lemma_gap_full(u0, r0.start as int, duplicate.start as int, duplicate.end as int, m0);
                    lemma_mul_mono(duplicate.start - r0.start, duplicate.end - r0.start, allocation_size as int);
                }
            }
            proof {
                lemma_gap_free(u0, r0.start as int, offset as int, r0.end as int, m0);
                lemma_mul_step(offset - r0.start, 1, allocation_size as int);
                lemma_mul_bound(r0.end - r0.start, allocation_size as int);
                if offset < r0.end { lemma_mul_mono(offset - r0.start + 1, r0.end - r0.start, allocation_size as int); }
            }
            recvd.replace_finish(replace);
            proof {
                let rr = set_int_range(r0.start as int, r0.end as int);
                lemma_rs_set_replaced(*recvd, m0, r0.start, r0.end);
                lemma_union_len(u0, rr);
                lemma_int_range(r0.start as int, r0.end as int);
                assert(rs_set(recvd@).subset_of(set_int_range(0, self.end as int))) by {
                    assert(u0.subset_of(set_int_range(0, old(self).end as int)));
                }
                // the last piece (`bytes`, if any) is the rest of the gap
                assert(added + bytes@.len() == rr.difference(u0).len());
                assert(unordered_ok(*recvd, self.bytes_read, self.end, seq_sum(self.data@, blen()) + bytes@.len()));
                assert(bytes@.len() > 0 ==> self.allocated + allocation_size <= a0 + 0x1_0000_0000);
            }
        } else if offset < self.bytes_read {
            if (offset + bytes.len() as u64) <= self.bytes_read {
                return Ok(());
            } else {
                let diff = self.bytes_read - offset;
                let ghost bb1 = bytes@;
                let ghost o1 = offset;
                offset += diff;
                bytes.advance(diff as usize);
                proof {
                    if live {
                        lemma_bytes_hold_sub(o1 as nat, bb1, diff as int, bb1.len() as int, m2);
                        assert((o1 as nat + diff) as nat == offset as nat);
                    }
                }
            }
        }

        // No early return when empty: the dedup loop above may already have pushed chunks.
        if !bytes.is_empty() {
            let ghost d0 = self.data@;
            let buffer = Buffer::new(offset, bytes, allocation_size);
            self.buffered += buffer.bytes.len();
            self.allocated += buffer.allocation_size;
            insert_ordered(&mut self.data, buffer);
            proof {
                lemma_inserted(d0, self.data@, buffer, self.end);
                if live { lemma_seq_holds_inserted(d0, self.data@, buffer, m2); }
                if live_d && unord {
                    // the last piece: the rest of the frame's range, a gap
                    let p = buffer;
                    lemma_gap_not_in(u0g, m0g, offset, r0.end);
                    assert forall|k: nat| p.offset <= k < p.offset + p.bytes@.len()
                        implies #[trigger] ffg.contains(k) by {
                        assert(!u0g.contains(k as int));
                        assert(!dlv.contains(k));
                        assert(m2.contains_key(k));
                        assert(r0.start <= k && k < r0.end);
                        assert(m2.dom().contains(k));
                    }
                    lemma_hold_restrict(p.offset as nat, p.bytes@, m2, ffg);
                    assert forall|j: int| 0 <= j < d0.len() implies apart(p, #[trigger] d0[j]) by {
                        lemma_gap_apart(p, d0[j], u0g, offset);
                    }
                    lemma_insert_apart(d0, self.data@, p);
                    lemma_seq_holds_inserted(d0, self.data@, p, m2.restrict(ffg));
                }
            }
        }
        // [port, Q3] unordered: the final free set is the one the buffers lie in
        proof {
            if live_d && unord {
                match &self.state {
                    State::Unordered { recvd } => {
                        let rv = *recvd;
                        assert(rs_set(rv@) =~= u0g.union(set_int_range(r0.start as int, r0.end as int)));
                        assert(free_set(m2, rv, dlv) =~= ffg);
                    },
                    _ => {},
                }
            }
        }
        proof {
            lemma_sum_le(self.data@);
            assert(bufs_ok(self));
            assert(self.allocated <= a0 + 0x1_0000_0000);
        }
        // `self.buffered` also counts duplicate bytes, therefore we use
        // `self.end - self.bytes_read` as an upper bound of buffered unique
        // bytes. This will cause a defragmentation if the amount of duplicate
        // bytes exceedes a proportion of the receive window size.
        let buffered = self.buffered.min((self.end - self.bytes_read) as usize);
        let over_allocation = self.allocated - buffered;
        // Rationale: on the one hand, we want to defragment rarely, ideally never
        // in non-pathological scenarios. However, a pathological or malicious
        // peer could send us one-byte frames, and since we use reference-counted
        // buffers in order to prevent copying, this could result in keeping a lot
        // of memory allocated. This limits over-allocation in proportion to the
        // buffered data. The constants are chosen somewhat arbitrarily and try to
        // balance between defragmentation overhead and over-allocation.
        let threshold = 32768.max(buffered * 3 / 2);
        // Small gapped frames hold over-allocation below the threshold, so bound the count too.
        if over_allocation > threshold || self.data.len() > COMPACT_THRESHOLD {
            self.defragment(0, Ghost(if live_d && unord { m2.restrict(ffg) } else { m2 }));
            // [port, Q3] the merged buffers keep the views
            proof {
                if live_d && unord {
                    lemma_sorted_apart(self.data@, 0);
                    assert forall|j: int| 0 <= j < self.data@.len() implies bytes_hold(
                        (#[trigger] self.data@[j]).offset as nat, self.data@[j].bytes@, m2) by {
                        lemma_hold_restrict(self.data@[j].offset as nat, self.data@[j].bytes@, m2, ffg);
                    }
                }
            }
            proof {
                assert(self.allocated <= self.end);
                assert(self.state matches State::Unordered { recvd } ==> unordered_ok(recvd, self.bytes_read, self.end,
                    seq_sum(self.data@, blen())));
            }
            // ngtcp2 uses a threshold of 4000 -- try to be a little more conservative?
            if self.data.len() > MAX_CHUNKS {
                return Err(TooManyChunks);
            }
        }

        Ok(())
    }

    /// Number of bytes consumed by the application
    pub(super) fn bytes_read(&self) -> (r: u64)
        ensures r == asm_read(self),
    {
        self.bytes_read
    }

    /// Discard all buffered data
    pub(super) fn clear(&mut self)
        requires asm_wf(old(self)),
        ensures asm_read(self) == asm_read(old(self)), asm_end(self) == asm_end(old(self)),
            asm_ordered(self) == asm_ordered(old(self)), asm_empty(self), asm_wf(self),
    {
        self.data.clear();
        self.buffered = 0;
        self.allocated = 0;
        proof { assert(self.data@ =~= Seq::<Buffer>::empty()); }
    }
}

/// A chunk of data from the receive stream
#[derive(Debug, PartialEq, Eq)]
pub struct Chunk {
    /// The offset in the stream
    pub offset: u64,
    /// The contents of the chunk
    pub bytes: Bytes,
}

impl Chunk {
    fn new(offset: u64, bytes: Bytes) -> (r: Self)
        ensures r.offset == offset, r.bytes == bytes,
    {
        Self { offset, bytes }
    }
}

#[derive(Debug, Eq)]
struct Buffer {
    offset: u64,
    bytes: Bytes,
    /// Size of the allocation behind `bytes`, if `defragmented == false`.
    /// Otherwise this will be set to `bytes.len()` by `try_mark_defragment`.
    /// Will never be less than `bytes.len()`.
    allocation_size: usize,
    defragmented: bool,
}

impl Buffer {
    /// Constructs a new fragmented Buffer
    fn new(offset: u64, bytes: Bytes, allocation_size: usize) -> (r: Self)
        ensures r.offset == offset, r.bytes == bytes, r.allocation_size == allocation_size, !r.defragmented,
    {
        Self {
            offset,
            bytes,
            allocation_size,
            defragmented: false,
        }
    }

    /// Constructs a new defragmented Buffer
    fn new_defragmented(offset: u64, bytes: Bytes) -> (r: Self)
        ensures r.offset == offset, r.bytes == bytes, r.allocation_size == bytes@.len(), r.defragmented,
    {
        let allocation_size = bytes.len();
        Self {
            offset,
            bytes,
            allocation_size,
            defragmented: true,
        }
    }

    /// Exclusive upper bound of the covered index range
    fn end(&self) -> (r: u64)
        requires bend(*self) <= u64::MAX,
        ensures r == bend(*self),
    {
        self.offset + self.bytes.len() as u64
    }

    /// Discards data before `offset` and flags `self` as defragmented if it has good utilization
    fn try_mark_defragment(&mut self, offset: u64)
        requires
            bend(*old(self)) <= u64::MAX, old(self).bytes@.len() <= old(self).allocation_size,
            !old(self).defragmented ==> old(self).allocation_size < max_payload(),
        ensures
            self.offset == (if old(self).offset >= offset { old(self).offset } else { offset }),
            bend(*self) == (if bend(*old(self)) >= offset { bend(*old(self)) } else { offset as int }),
            self.bytes@.len() <= old(self).bytes@.len(), self.bytes@.len() <= self.allocation_size,
            self.defragmented ==> self.allocation_size == self.bytes@.len(),
            !self.defragmented ==> self.allocation_size == old(self).allocation_size && !old(self).defragmented,
            // [port, Q3] what is left is the old bytes past the duplicate prefix
            self.offset >= old(self).offset,
            forall|i: int| 0 <= i < self.bytes@.len()
                ==> #[trigger] self.bytes@[i] == old(self).bytes@[i + (self.offset - old(self).offset)],
    {
        let duplicate = offset.saturating_sub(self.offset) as usize;
        self.offset = self.offset.max(offset);
        if duplicate >= self.bytes.len() {
            // All bytes are duplicate
            self.bytes = Bytes::new();
            self.defragmented = true;
            self.allocation_size = 0;
            return;
        }
        self.bytes.advance(duplicate);
        // Make sure that fragmented buffers with high utilization become defragmented and
        // defragmented buffers remain defragmented
        self.defragmented = self.defragmented || self.bytes.len() * 6 / 5 >= self.allocation_size;
        if self.defragmented {
            // Make sure that defragmented buffers do not contribute to over-allocation
            self.allocation_size = self.bytes.len();
        }
    }
}

} // verus!

// [port, Q2] outside `verus!`, unverified: the order, used only by the trusted `insert_ordered` and `count_before`
impl Ord for Buffer {
    // Ascending offset, longer chunks first at equal offsets
    fn cmp(&self, other: &Self) -> Ordering {
        self.offset
            .cmp(&other.offset)
            .then(other.bytes.len().cmp(&self.bytes.len()))
    }
}

impl PartialOrd for Buffer {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl PartialEq for Buffer {
    fn eq(&self, other: &Self) -> bool {
        (self.offset, self.bytes.len()) == (other.offset, other.bytes.len())
    }
}

verus! {

#[derive(Debug, Default)]
enum State {
    #[default]
    Ordered,
    Unordered {
        /// The set of offsets that have been received from the peer, including portions not yet
        /// read by the application.
        recvd: RangeSet,
    },
}

impl State {
    fn is_ordered(&self) -> (r: bool)
        ensures r == (*self is Ordered),
    {
        matches!(self, Self::Ordered)
    }
}

/// Error indicating that an ordered read was performed on a stream after an unordered read
#[derive(Debug)]
pub(crate) struct IllegalOrderedRead;

/// Error indicating that too many chunks are buffered due to maliciously small/gapped frames
#[derive(Debug)]
pub(crate) struct TooManyChunks;

/// O(1) for a frame in order or below everything buffered, otherwise an insert that
/// shifts up to half of `data` (see `COMPACT_THRESHOLD`)
// [port, QT4] one std call chain with closures (`back().is_none_or(..)`, `front().is_some_and(..)`,
// `partition_point(..)`), trusted for: the buffer is inserted at some position (the order is not a safety property)
#[verifier::external_body]
fn insert_ordered(data: &mut VecDeque<Buffer>, buffer: Buffer)
    ensures exists|i: int| 0 <= i <= old(data)@.len() && data@ == old(data)@.insert(i, buffer),
{
    if data.back().is_none_or(|back| *back <= buffer) {
        data.push_back(buffer);
        return;
    }
    // Order among equal chunks is unspecified, as it was under the heap, so a duplicate
    // of the front takes this path rather than an insert
    if data.front().is_some_and(|front| buffer <= *front) {
        data.push_front(buffer);
        return;
    }
    let idx = data.partition_point(|chunk| *chunk <= buffer);
    data.insert(idx, buffer);
}

/// [port, T9-call] `read`'s `self.data.iter().take_while(|other| **other < front).count()` (a closure over an iterator
/// chain), trusted for: the count is at most the length.
#[verifier::external_body]
fn count_before(data: &VecDeque<Buffer>, front: &Buffer) -> (r: usize)
    ensures r <= data@.len(),
{
    data.iter().take_while(|other| **other < *front).count()
}

/// [port, T9-call] `defragment`'s `mem::take(&mut self.data)`, trusted for: the deque is moved out, an empty one left.
#[verifier::external_body]
fn take_data(data: &mut VecDeque<Buffer>) -> (r: VecDeque<Buffer>)
    ensures r@ == old(data)@, data@.len() == 0,
{
    mem::take(data)
}

/// Bound on the number of distinct spans kept for a stream
///
/// Independent of how much memory those spans over-allocate. A frame is rejected only
/// if compaction cannot get the count back down to this.
const MAX_CHUNKS: usize = 1024;

/// Minimum size of a defragmented chunk that is retained without coalescing.
///
/// Chunks below this size will be copied on every compaction. 128 bytes balances
/// being cheap to copy while reducing the overhead of many small buffer nodes.
const MIN_RETAINED_CHUNK_SIZE: usize = 128;

/// Chunk count past which `insert` compacts before deciding whether to reject
///
/// Above `MAX_CHUNKS` so a flood of mergeable frames cannot force a defragmentation
/// per frame.
const COMPACT_THRESHOLD: usize = 2 * MAX_CHUNKS;

} // verus!
