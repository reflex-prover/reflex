//! Representation of undelivered CRYPTO bytes by disjoint, nonempty blocks.
use vstd::prelude::*;
use super::std_ops::BlocksView;
use crate::protocol::Pqsee::model::*;

verus! {
pub open spec fn hit(m: BlocksView, k: u64, i: int) -> bool {
    m.contains_key(k) && k <= i < k + m[k]@.len()
}

pub open spec fn rep(m: BlocksView, b: Bytes, f: Memory) -> bool {
    &&& agrees(b,f)
    &&& forall|k:u64| #[trigger] m.contains_key(k) ==> {
        &&& b.len() <= k && m[k]@.len() > 0 && k + m[k]@.len() <= u64::MAX
        &&& forall|j:u64| #[trigger] m.contains_key(j) && k < j ==> k + m[k]@.len() <= j
        &&& forall|i:int| k <= i < k + m[k]@.len() ==> #[trigger] f(i) == Some(m[k]@[i-k])
    }
    &&& forall|i:int| i >= b.len() && (#[trigger] f(i)) is Some ==> exists|k:u64| #[trigger] hit(m,k,i)
}

pub open spec fn partial(f: Memory, o: int, d: Bytes, a: int) -> Memory {
    |i:int| if i < a { overlay(f,o,d)(i) } else { f(i) }
}

pub proof fn begin(f: Memory, b: Bytes, o: int, d: Bytes, a: int)
    requires agrees(b,f), 0 <= o, a == if o < b.len() { b.len() as int } else { o },
    ensures partial(f,o,d,a) == f,
{
    assert(partial(f,o,d,a) =~= f);
}

pub proof fn skip_block(m: BlocksView, b: Bytes, f: Memory, o: int, d: Bytes, a:int, k:u64)
    requires rep(m,b,partial(f,o,d,a)), hit(m,k,a),
    ensures partial(f,o,d,a) == partial(f,o,d,k+m[k]@.len()),
{
    let g = partial(f,o,d,a);
    assert(m.contains_key(k));
    assert forall|i:int| #[trigger] g(i) == partial(f,o,d,k+m[k]@.len())(i) by {
        if a <= i < k+m[k]@.len() { assert(g(i) is Some); }
    }
    assert(g =~= partial(f,o,d,k+m[k]@.len()));
}

pub open spec fn clear(m: BlocksView, a: u64, z: u64) -> bool {
    forall|j:u64| #[trigger] m.contains_key(j) ==> j+m[j]@.len() <= a || z <= j
}

pub proof fn fill(m: BlocksView, b: Bytes, f: Memory, o: int, d: Bytes, a:u64, z:u64, v:Vec<u8>)
    requires rep(m,b,partial(f,o,d,a as int)), clear(m,a,z),
        o <= a < z <= o+d.len(), b.len() <= a, v@ == d.subrange(a-o,z-o),
    ensures rep(m.insert(a,v),b,partial(f,o,d,z as int)),
{
    let g = partial(f,o,d,a as int);
    let h = partial(f,o,d,z as int);
    let n = m.insert(a,v);
    assert(!m.contains_key(a));
    assert forall|i:int| a <= i < z implies (#[trigger] h(i)) == Some(v@[i-a]) by {
        if g(i) is Some {
            let k = choose|k:u64| #[trigger] hit(m,k,i);
            assert(m.contains_key(k));
            assert(false);
        }
    }
    assert forall|i:int| 0 <= i < b.len() implies #[trigger] h(i) == Some(b[i]) by { assert(g(i) == Some(b[i])); }
    assert forall|k:u64| #[trigger] n.contains_key(k) implies {
        &&& b.len() <= k && n[k]@.len() > 0 && k+n[k]@.len() <= u64::MAX
        &&& forall|j:u64| #[trigger] n.contains_key(j) && k < j ==> k+n[k]@.len() <= j
        &&& forall|i:int| k <= i < k+n[k]@.len() ==> #[trigger] h(i) == Some(n[k]@[i-k])
    } by {
        if k != a { assert(m.contains_key(k)); }
        assert forall|j:u64| #[trigger] n.contains_key(j) && k < j implies k+n[k]@.len() <= j by {
            if j != a { assert(m.contains_key(j)); }
        }
        assert forall|i:int| k <= i < k+n[k]@.len() implies #[trigger] h(i) == Some(n[k]@[i-k]) by {
            if k != a { assert(g(i) == Some(m[k]@[i-k])); }
        }
    }
    assert forall|i:int| i >= b.len() && (#[trigger] h(i)) is Some implies exists|k:u64| #[trigger] hit(n,k,i) by {
        if a <= i < z { assert(hit(n,a,i)); }
        else {
            assert(g(i) is Some);
            let k = choose|k:u64| #[trigger] hit(m,k,i);
            assert(hit(n,k,i));
        }
    }
}

pub proof fn consume(m: BlocksView, b: Bytes, f: Memory, k:u64)
    requires rep(m,b,f), k == b.len(), m.contains_key(k),
    ensures rep(m.remove(k),b+m[k]@,f), m[k]@.len() > 0, k+m[k]@.len() <= u64::MAX,
{
    let n = m.remove(k);
    let c = b+m[k]@;
    assert forall|i:int| 0 <= i < c.len() implies #[trigger] f(i) == Some(c[i]) by {}
    assert forall|j:u64| #[trigger] n.contains_key(j) implies {
        &&& c.len() <= j && n[j]@.len() > 0 && j+n[j]@.len() <= u64::MAX
        &&& forall|r:u64| #[trigger] n.contains_key(r) && j < r ==> j+n[j]@.len() <= r
        &&& forall|i:int| j <= i < j+n[j]@.len() ==> #[trigger] f(i) == Some(n[j]@[i-j])
    } by { assert(m.contains_key(j)); }
    assert forall|i:int| i >= c.len() && (#[trigger] f(i)) is Some implies exists|r:u64| #[trigger] hit(n,r,i) by {
        let r = choose|r:u64| #[trigger] hit(m,r,i);
        assert(hit(n,r,i));
    }
}

pub proof fn gap(m: BlocksView, b: Bytes, f: Memory, k:u64)
    requires rep(m,b,f), k == b.len(), !m.contains_key(k),
    ensures f(k as int) is None,
{
    if f(k as int) is Some {
        let j = choose|j:u64| #[trigger] hit(m,j,k as int);
        assert(m.contains_key(j));
    }
}
} // verus!
