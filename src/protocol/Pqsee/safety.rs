//! Safety at every boundary and across any two ordered boundaries.
use vstd::prelude::*;
use super::model::*;

verus! {

pub open spec fn safe(s: State) -> bool {
    match s {
        State::Host => true,
        State::Tcp(t) => t.pos >= 0,
        State::Tls(t) => match t.active {
            None => t.at == 0 && !t.waiting && (t.halted || (!complete(t.a) && !complete(t.b))),
            Some(d) => !t.halted && 0 <= t.at <= buf(t,d).len() && !complete(buf(t,!d)),
        },
        State::Crypto(q) => agrees(q.prefix, q.seen) &&
            (q.prefix.len() >= 4 && size(q.prefix) > 16640 ==> wire(q.prefix).len() == 0) &&
            (q.prefix.len() >= 4 && size(q.prefix) <= 16640 ==> wire(q.prefix).len() <= 5 + size(q.prefix)),
    }
}

pub open spec fn keeps(s: State, t: State) -> bool {
    match (s,t) {
        (State::Host, State::Host) => true,
        (State::Tcp(a), State::Tcp(b)) => a.pos <= b.pos && (a.lost ==> b.lost && b.pos == a.pos)
            && a.observed.subset_of(b.observed),
        (State::Tls(a), State::Tls(b)) => a.halted ==> a == b,
        (State::Crypto(a), State::Crypto(b)) => {
            &&& forall|i: int| (#[trigger] (a.seen)(i)) is Some ==> (b.seen)(i) == (a.seen)(i)
            &&& a.prefix.is_prefix_of(b.prefix)
            &&& wire(a.prefix).is_prefix_of(wire(b.prefix))
        },
        _ => false,
    }
}

pub open spec fn chunk(pos: int, xs: Seq<Bytes>, obs: Set<Piece>, j: int) -> bool {
    let k = pos + span(xs.take(j));
    &&& xs[j].len() > 0
    &&& span(xs.take(j+1)) == span(xs.take(j)) + xs[j].len()
    &&& exists|p: Piece| #[trigger] obs.contains(p) && p.0 <= k < p.0 + p.1.len()
        && xs[j] == p.1.skip(k-p.0)
}

pub proof fn batch(pos: int, xs: Seq<Bytes>, obs: Set<Piece>)
    requires contiguous(pos,xs,obs),
    ensures span(xs) >= 0,
        forall|j: int| 0 <= j < xs.len() ==> #[trigger] chunk(pos,xs,obs,j),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let n = xs.len()-1;
        let rest = xs.drop_last();
        batch(pos,rest,obs);
        let k = pos + span(rest);
        let p = choose|p: Piece| #[trigger] obs.contains(p) && p.0 <= k < p.0 + p.1.len()
            && xs.last() == p.1.skip(k-p.0);
        assert(xs.take(n) =~= rest);
        assert(xs.take(n+1) =~= xs);
        assert forall|j: int| 0 <= j < xs.len() implies #[trigger] chunk(pos,xs,obs,j) by {
            if j < n {
                assert(chunk(pos,rest,obs,j));
                assert(rest.take(j) =~= xs.take(j));
                assert(rest.take(j+1) =~= xs.take(j+1));
            } else { assert(xs[j] == p.1.skip(k-p.0)); }
        }
    }
}

pub proof fn initial(s: State)
    requires init(s),
    ensures safe(s),
{
    if !(s is Host) {
        let k = choose|k: Kind| s == #[trigger] start(k);
        match k { Kind::Tcp(_) => {}, Kind::Tls => {}, Kind::Crypto => {} }
    }
}

pub proof fn step(s: State, e: Act, t: State)
    requires safe(s), action(s,e,t),
    ensures safe(t), keeps(s,t),
{
    match (s,t) {
        (State::Tcp(a), State::Tcp(b)) => {
            let xs = e.output.unwrap()->Chunks_0;
            batch(a.pos,xs,b.observed);
            assert(a.observed.subset_of(b.observed));
        },
        (State::Tls(a), State::Tls(b)) => {
            if a.active is Some {
                let d = a.active.unwrap();
                let x = buf(a,d).skip(a.at);
                if complete(x) { assert(4 <= size(x) <= x.len()); }
            }
        },
        (State::Crypto(a), State::Crypto(b)) => {
            let z = e.output.unwrap()->Forward_0;
            assert(wire(a.prefix).is_prefix_of(wire(a.prefix)+z));
            if b.prefix.len() >= 4 && size(b.prefix) <= 16640 {
                assert(size(b.prefix) >= 4);
                assert(header(size(b.prefix)).len() == 5);
            }
        },
        _ => {},
    }
}

pub proof fn transitive(x: State, y: State, z: State)
    requires keeps(x,y), keeps(y,z),
    ensures keeps(x,z),
{
    match (x,y,z) {
        (State::Tcp(a),State::Tcp(b),State::Tcp(c)) => {
            assert(a.observed.subset_of(c.observed));
        },
        (State::Crypto(a),State::Crypto(b),State::Crypto(c)) => {
            assert forall|i: int| (#[trigger] (a.seen)(i)) is Some implies (c.seen)(i) == (a.seen)(i) by {
                assert((b.seen)(i) == (a.seen)(i));
            }
            assert(a.prefix.is_prefix_of(c.prefix));
            assert(wire(a.prefix).is_prefix_of(wire(c.prefix)));
        },
        _ => {},
    }
}

pub open spec fn behavior(h: Seq<State>) -> bool {
    &&& h.len() > 0 && init(h[0])
    &&& forall|i: int| 0 <= i < h.len()-1 ==> next(#[trigger] h[i],h[i+1])
}

pub proof fn theorem_safety(h: Seq<State>, i: int, j: int)
    requires behavior(h), 0 <= i <= j < h.len(),
    ensures safe(h[j]), keeps(h[i],h[j]),
    decreases j,
{
    if j == 0 { initial(h[0]); }
    else {
        theorem_safety(h, if i < j { i } else { j-1 }, j-1);
        assert(next(h[j-1],h[j]));
        let e = choose|e: Act| #[trigger] action(h[j-1],e,h[j]);
        step(h[j-1],e,h[j]);
        if i < j { transitive(h[i],h[j-1],h[j]); }
    }
}
} // verus!
