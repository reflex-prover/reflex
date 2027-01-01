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
        State::Dns(d) => forall|c: bool| dns_ok(#[trigger] dns_side(d,c), c),
        State::Flow(f) => flow_ok(f),
        State::Ike(q) => ike_ok(q),
    }
}
/// After `n` requests and `k` responses, the record has the response and the requests that were kept then.
pub open spec fn at(q: Ike, r: Record, n: int, k: int) -> bool {
    &&& 0 <= n <= q.requests.len() && 0 < k <= q.responses.len()
    &&& accepted(q.responses.take(k)) == Some(r.response) && r == record(held(q.requests.take(n)), r.response)
}
/// At most one record, with a response that accepted and the request of that time.
pub open spec fn ike_ok(q: Ike) -> bool {
    &&& q.written.len() <= 1
    &&& q.written.len() == 1 ==> accepted(q.responses) is Some && exists|n: int, k: int| #[trigger] at(q, q.written[0], n, k)
}
pub open spec fn ike_keeps(a: Ike, b: Ike) -> bool {
    a.requests.is_prefix_of(b.requests) && a.responses.is_prefix_of(b.responses) && a.written.is_prefix_of(b.written)
}
pub open spec fn dns_ok(x: DnsSide, client: bool) -> bool { x.given == dns_due(x.known, x.all, client) }

/// The calls in order: how many connections were opened, and which one is open.
/// `None` if a call is out of place, such as data for a connection that has ended.
pub open spec fn track(calls: Seq<Call>) -> Option<(int, Option<int>)>
    decreases calls.len(),
{
    if calls.len() == 0 { Some((0, None)) } else {
        match (track(calls.drop_last()), calls.last()) {
            (Some((n, None)), Call::Open(id, _)) => if id == n { Some((n + 1, Some(id))) } else { None },
            (Some((n, Some(at))), Call::End(id)) => if id == at { Some((n, None)) } else { None },
            (Some((n, Some(at))), Call::Data(id, _, _)) => if id == at { Some((n, Some(at))) } else { None },
            _ => None,
        }
    }
}
/// The bytes that the parser of one connection has of one side.
pub open spec fn stream(calls: Seq<Call>, id: int, orig: bool) -> Bytes
    decreases calls.len(),
{
    if calls.len() == 0 { seq![] } else {
        let rest = stream(calls.drop_last(), id, orig);
        match calls.last() { Call::Data(i, o, b) => if i == id && o == orig { rest + b } else { rest }, _ => rest }
    }
}
/// Each byte that a parser has was observed in this connection at its own place in the stream.
pub open spec fn half_ok(calls: Seq<Call>, id: int, orig: bool, h: Half) -> bool {
    &&& h.tcp.pos == stream(calls, id, orig).len()
    &&& sourced(h.tcp.observed, 0, stream(calls, id, orig))
    &&& h.first is None <==> h.tcp.seq is None
}
pub open spec fn flow_ok(f: Flow) -> bool {
    &&& f.next >= 0
    &&& track(f.calls) == Some((f.next, match f.live { Some(l) => Some(l.id), None => None }))
    &&& f.live matches Some(l) ==> l.id == f.next - 1 && half_ok(f.calls, l.id, true, l.orig) && half_ok(f.calls, l.id, false, l.resp)
}
pub open spec fn half_keeps(a: Half, b: Half) -> bool {
    &&& a.first is Some ==> b.first == a.first && b.whole == a.whole
    &&& a.tcp.pos <= b.tcp.pos && a.tcp.observed.subset_of(b.tcp.observed) && (a.tcp.lost ==> b.tcp.lost && b.tcp.pos == a.tcp.pos)
}
/// Within a connection the facts of a side stay. A connection that ended does not come back.
pub open spec fn flow_keeps(a: Flow, b: Flow) -> bool {
    &&& a.calls.is_prefix_of(b.calls) && a.next <= b.next
    &&& a.next == b.next && b.live is Some ==> {
        &&& a.live is Some
        &&& a.live.unwrap().id == b.live.unwrap().id && a.live.unwrap().orig_a == b.live.unwrap().orig_a
        &&& a.live.unwrap().closing ==> b.live.unwrap().closing
        &&& half_keeps(a.live.unwrap().orig, b.live.unwrap().orig) && half_keeps(a.live.unwrap().resp, b.live.unwrap().resp)
    }
}
pub open spec fn dns_skipped(x: DnsSide, client: bool) -> bool { x.all.len() > 0 && !x.known && !dns_fits(x.all, client) }
pub open spec fn dns_keeps(x: DnsSide, y: DnsSide, client: bool) -> bool {
    &&& x.all.is_prefix_of(y.all) && x.given.is_prefix_of(y.given)
    &&& x.all.len() > 0 ==> y.known == x.known
    &&& dns_skipped(x, client) ==> dns_skipped(y, client) && (x.given.len() == 0 ==> y.given.len() == 0)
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
        (State::Dns(a), State::Dns(b)) => forall|c: bool| dns_keeps(dns_side(a,c), #[trigger] dns_side(b,c), c),
        (State::Flow(a), State::Flow(b)) => flow_keeps(a,b),
        (State::Ike(a), State::Ike(b)) => ike_keeps(a,b),
        _ => false,
    }
}

pub open spec fn chunk(pos: int, xs: Seq<Bytes>, obs: Set<Piece>, j: int) -> bool {
    let k = pos + span(xs.take(j));
    &&& xs[j].len() > 0
    &&& span(xs.take(j+1)) == span(xs.take(j)) + xs[j].len()
    &&& sourced(obs, k, xs[j])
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
        assert(xs.take(n) =~= rest);
        assert(xs.take(n+1) =~= xs);
        assert forall|j: int| 0 <= j < xs.len() implies #[trigger] chunk(pos,xs,obs,j) by {
            if j < n {
                assert(chunk(pos,rest,obs,j));
                assert(rest.take(j) =~= xs.take(j));
                assert(rest.take(j+1) =~= xs.take(j+1));
            } else { assert(xs[j] == xs.last()); }
        }
    }
}

proof fn dns_grows(d: Dns, e: Dns, known: bool, client: bool, b: Bytes, out: Bytes)
    requires dns_step(d,e,known,client,b,out), forall|c: bool| dns_ok(#[trigger] dns_side(d,c), c),
    ensures forall|c: bool| dns_ok(#[trigger] dns_side(e,c), c),
        forall|c: bool| dns_keeps(dns_side(d,c), #[trigger] dns_side(e,c), c),
{
    let (x,y) = (dns_side(d,client), dns_side(e,client));
    assert(dns_ok(x,client));
    assert(x.all =~= y.all.take(x.all.len() as int));
    assert(x.given =~= y.given.take(x.given.len() as int));
    if dns_skipped(x,client) {
        let i = choose|i: int| 0 <= i < x.all.len() && i < 8 && !#[trigger] dns_byte(x.all,i,client);
        assert(y.all[i] == x.all[i] && y.all[0] == x.all[0]);
        assert(!dns_byte(y.all,i,client));
    }
    assert forall|c: bool| dns_ok(#[trigger] dns_side(e,c), c) && dns_keeps(dns_side(d,c), dns_side(e,c), c) by {
        assert(dns_ok(dns_side(d,c),c));
        if c != client { assert(dns_side(e,c) == dns_side(d,c)); }
    }
}

/// No call names a connection that is not open yet.
proof fn unopened(calls: Seq<Call>, id: int, orig: bool)
    requires track(calls) is Some, id >= track(calls).unwrap().0,
    ensures stream(calls,id,orig) == Bytes::empty(), track(calls).unwrap().0 >= 0,
        track(calls).unwrap().1 matches Some(at) ==> 0 <= at < track(calls).unwrap().0,
    decreases calls.len(),
{
    if calls.len() > 0 {
        let rest = calls.drop_last();
        unopened(rest, id, orig);
    }
}

proof fn call(calls: Seq<Call>, c: Call)
    ensures calls.push(c).drop_last() == calls, calls.push(c).last() == c,
{ assert(calls.push(c).drop_last() =~= calls); }

/// The chunks of one packet reach the parser of its connection, and extend its stream.
proof fn passes(calls: Seq<Call>, n: int, id: int, orig: bool, xs: Seq<Bytes>, pos: int, obs: Set<Piece>)
    requires track(calls) == Some((n,Some(id))), contiguous(pos,xs,obs),
        pos == stream(calls,id,orig).len(), sourced(obs,0,stream(calls,id,orig)),
    ensures ({
        let after = calls + data_calls(id,orig,xs);
        &&& track(after) == Some((n,Some(id)))
        &&& stream(after,id,orig).len() == pos + span(xs)
        &&& sourced(obs,0,stream(after,id,orig))
        &&& stream(after,id,!orig) == stream(calls,id,!orig)
    }),
    decreases xs.len(),
{
    let after = calls + data_calls(id,orig,xs);
    if xs.len() == 0 { assert(after =~= calls); } else {
        let rest = xs.drop_last();
        passes(calls,n,id,orig,rest,pos,obs);
        let before = calls + data_calls(id,orig,rest);
        assert(after =~= before.push(Call::Data(id,orig,xs.last())));
        call(before,Call::Data(id,orig,xs.last()));
        let a = stream(before,id,orig);
        let b = stream(after,id,orig);
        assert(b == a + xs.last());
        assert forall|i: int| 0 <= i < b.len() implies seen_at(obs,0+i,#[trigger] b[i]) by {
            if i < a.len() { assert(b[i] == a[i]); assert(seen_at(obs,0+i,a[i])); }
            else { let j = i - a.len(); assert(b[i] == xs.last()[j]); assert(seen_at(obs,pos+span(rest)+j,xs.last()[j])); }
        }
    }
}

proof fn wider(a: Set<Piece>, b: Set<Piece>, x: Bytes)
    requires a.subset_of(b), sourced(a,0,x),
    ensures sourced(b,0,x),
{
    assert forall|i: int| 0 <= i < x.len() implies seen_at(b,0+i,#[trigger] x[i]) by {
        assert(seen_at(a,0+i,x[i]));
        let p = choose|p: Piece| #[trigger] a.contains(p) && p.0 <= 0+i < p.0 + p.1.len() && p.1[0+i-p.0] == x[i];
        assert(b.contains(p));
    }
}

/// One packet in the connection that takes it.
proof fn taken(calls: Seq<Call>, n: int, l: Live, m: Live, p: Pkt, xs: Seq<Bytes>)
    requires track(calls) == Some((n,Some(l.id))), takes(l,m,p,xs),
        half_ok(calls,l.id,true,l.orig), half_ok(calls,l.id,false,l.resp),
    ensures ({
        let after = calls + data_calls(l.id,p.from_a == l.orig_a,xs);
        &&& track(after) == Some((n,Some(l.id)))
        &&& half_ok(after,l.id,true,m.orig) && half_ok(after,l.id,false,m.resp)
        &&& half_keeps(l.orig,m.orig) && half_keeps(l.resp,m.resp)
    }),
{
    let orig = p.from_a == l.orig_a;
    let (x,y) = (half(l,orig),half(m,orig));
    let t = based(x.tcp,y.first);
    assert(half_ok(calls,l.id,orig,x) && half_ok(calls,l.id,!orig,half(l,!orig)));
    if xs.len() == 0 && may_lose(t,y.tcp) {
        assert(calls + data_calls(l.id,orig,xs) =~= calls);
    } else {
        let z = choose|z: Tcp| #[trigger] tcp_step(t,z,data_at(p),p.data,xs) && may_lose(z,y.tcp);
        assert(t.observed.subset_of(z.observed));
        batch(t.pos,xs,z.observed);
        wider(t.observed,z.observed,stream(calls,l.id,orig));
        passes(calls,n,l.id,orig,xs,t.pos,z.observed);
    }
    let after = calls + data_calls(l.id,orig,xs);
    assert(half_ok(after,l.id,orig,y) && half_ok(after,l.id,!orig,half(m,!orig)));
    assert(half_keeps(x,y) && half_keeps(half(l,!orig),half(m,!orig)));
}

proof fn flows(f: Flow, g: Flow, m: Msg, out: Seq<Call>)
    requires flow_ok(f), flow_step(f,g,m,out),
    ensures flow_ok(g), flow_keeps(f,g),
{
    assert(f.calls =~= g.calls.take(f.calls.len() as int));
    match m {
        Msg::Packet(p) => {
            let (replace,xs) = choose|replace: bool, xs: Seq<Bytes>| #[trigger] packet_step(f,g,p,out,replace,xs);
            if f.live is None && !p.syn && p.data.len() == 0 { assert(g.calls =~= f.calls); } else {
                let fresh = f.live is None || replace;
                let l = holder(f,p,replace);
                let ended = f.calls + ends(f,replace);
                if replace { assert(ended =~= f.calls.push(Call::End(f.live.unwrap().id))); call(f.calls,Call::End(f.live.unwrap().id)); }
                else { assert(ended =~= f.calls); }
                let opened = if fresh { ended.push(Call::Open(l.id,l.orig_a)) } else { ended };
                if fresh {
                    call(ended,Call::Open(l.id,l.orig_a));
                    unopened(ended,f.next,true);
                    unopened(ended,f.next,false);
                }
                taken(opened,g.next,l,g.live.unwrap(),p,xs);
                assert(g.calls =~= opened + data_calls(l.id,p.from_a == l.orig_a,xs));
            }
        },
        _ => {
            if f.live is Some { assert(g.calls =~= f.calls.push(Call::End(f.live.unwrap().id))); call(f.calls,Call::End(f.live.unwrap().id)); }
            else { assert(g.calls =~= f.calls); }
        },
    }
}

pub open spec fn names(c: Call) -> int { match c { Call::Open(i,_) => i, Call::End(i) => i, Call::Data(i,_,_) => i } }
pub open spec fn past(calls: Seq<Call>, id: int) -> bool {
    track(calls) matches Some((n,at)) && id < n && at != Some(id)
}
/// What `track` means: each connection is opened and ended at most once, and nothing follows its end.
pub proof fn ended_once(calls: Seq<Call>, i: int, j: int)
    requires track(calls) is Some, 0 <= i < j < calls.len(), calls[i] is End,
    ensures names(calls[j]) != names(calls[i]), past(calls,names(calls[i])),
    decreases calls.len(),
{
    let rest = calls.drop_last();
    let id = names(calls[i]);
    unopened(rest,track(rest).unwrap().0,true);
    if i < rest.len() - 1 {
        if j < rest.len() { ended_once(rest,i,j); } else { ended_once(rest,i,rest.len()-1); }
    } else {
        unopened(rest.drop_last(),track(rest.drop_last()).unwrap().0,true);
        assert(rest.last() == calls[i]);
    }
}

proof fn negotiates(q: Ike, r: Ike, m: Msg, out: Option<Record>)
    requires ike_ok(q), ike_step(q,r,m,out),
    ensures ike_ok(r), ike_keeps(q,r),
{
    if m is Note {
        let x = m->Note_1;
        assert(q.responses.push(x).drop_last() =~= q.responses);
        assert(q.requests =~= q.requests.push(x).take(q.requests.len() as int));
        assert(q.responses =~= q.responses.push(x).take(q.responses.len() as int));
    }
    assert(q.written =~= r.written.take(q.written.len() as int));
    if q.written.len() == 1 {
        let (n, k) = choose|n: int, k: int| #[trigger] at(q, q.written[0], n, k);
        assert(r.requests.take(n) =~= q.requests.take(n) && r.responses.take(k) =~= q.responses.take(k));
        assert(at(r, r.written[0], n, k));
    } else if r.written.len() == 1 {
        let (n, k) = (r.requests.len() as int, r.responses.len() as int);
        assert(r.requests.take(n) =~= r.requests && r.responses.take(k) =~= r.responses);
        assert(at(r, r.written[0], n, k));
    }
}

/// What is kept as the accepted response was observed, and it accepted.
pub proof fn observed(xs: Seq<Note>)
    requires accepted(xs) is Some,
    ensures accepts(accepted(xs).unwrap()), xs.contains(accepted(xs).unwrap()),
    decreases xs.len(),
{
    let rest = xs.drop_last();
    if accepted(rest) is Some && accepted(xs) == accepted(rest) {
        observed(rest);
        let i = choose|i: int| 0 <= i < rest.len() && rest[i] == accepted(rest).unwrap();
        assert(xs[i] == rest[i]);
    } else { assert(xs[xs.len() - 1] == accepted(xs).unwrap()); }
}
/// The same for the request that is kept.
/// Each request that is held came, and at most eight are held.
pub proof fn asked(xs: Seq<Note>)
    ensures held(xs).len() <= cap(), xs.len() > 0 ==> held(xs).len() > 0,
        forall|i: int| 0 <= i < held(xs).len() ==> xs.contains(#[trigger] held(xs)[i]),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let rest = xs.drop_last();
        asked(rest);
        assert forall|i: int| 0 <= i < held(xs).len() implies xs.contains(#[trigger] held(xs)[i]) by {
            let m = held(xs)[i];
            if m == xs.last() { assert(xs[xs.len() - 1] == m); }
            else {
                assert(exists|j: int| 0 <= j < held(rest).len() && held(rest)[j] == m) by {
                    if held(rest).len() >= cap() && !(0 <= place(held(rest), xs.last()) < held(rest).len()) { assert(held(rest)[i + 1] == m); }
                    else { assert(held(rest)[i] == m); }
                }
                let j = choose|j: int| 0 <= j < held(rest).len() && held(rest)[j] == m;
                assert(rest.contains(held(rest)[j]));
                let k = choose|k: int| 0 <= k < rest.len() && rest[k] == m;
                assert(xs[k] == m);
            }
        }
    }
}
proof fn among(h: Seq<Note>, response: Option<Note>)
    ensures last_that(h, response) matches Some(m) ==> h.contains(m) && match response { Some(x) => has_key(m, x), None => m.share is None },
    decreases h.len(),
{
    if h.len() > 0 {
        if last_that(h, response) == Some(h.last()) { assert(h[h.len() - 1] == h.last()); }
        if match response { Some(x) => !has_key(h.last(), x), None => h.last().share is Some } {
            among(h.drop_last(), response);
            if last_that(h, response) is Some {
                let m = last_that(h, response).unwrap();
                let i = choose|i: int| 0 <= i < h.drop_last().len() && h.drop_last()[i] == m;
                assert(h[i] == m);
            }
        }
    }
}
/// The request in a record came, and it has no key for another method than the response takes.
pub proof fn belongs(xs: Seq<Note>, response: Note)
    ensures record(held(xs), response).request matches Some(m) ==> xs.contains(m) && (m.share is None || has_key(m, response)),
{
    asked(xs);
    among(held(xs), Some(response));
    among(held(xs), None);
    if let Some(m) = answered(held(xs), response) {
        let i = choose|i: int| 0 <= i < held(xs).len() && held(xs)[i] == m;
        assert(xs.contains(held(xs)[i]));
    }
}

/// Once the wait is over, an accepted negotiation has its record, and one that was refused has none.
pub proof fn finished(q: Ike, r: Ike, out: Option<Record>)
    requires ike_ok(q), ike_step(q,r,Msg::Finish,out),
    ensures r.written.len() == if accepted(r.responses) is Some { 1int } else { 0 },
{ negotiates(q,r,Msg::Finish,out); }

pub proof fn initial(s: State)
    requires init(s),
    ensures safe(s),
{
    if !(s is Host) {
        let k = choose|k: Kind| s == #[trigger] start(k);
        match k { Kind::Tcp(_) => {}, Kind::Tls => {}, Kind::Crypto => {}, Kind::Dns => {}, Kind::Flow => {}, Kind::Ike => {} }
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
        (State::Dns(a), State::Dns(b)) => {
            let m = e.input.unwrap();
            dns_grows(a,b,m->DnsChunk_0,m->DnsChunk_1,m->DnsChunk_2,e.output.unwrap()->Fed_0);
        },
        (State::Flow(a), State::Flow(b)) => { flows(a,b,e.input.unwrap(),e.output.unwrap()->Calls_0); },
        (State::Ike(a), State::Ike(b)) => { negotiates(a,b,e.input.unwrap(),e.output.unwrap()->Logged_0); },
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
        (State::Dns(a),State::Dns(b),State::Dns(c)) => {
            assert forall|s: bool| dns_keeps(dns_side(a,s), #[trigger] dns_side(c,s), s) by {
                assert(dns_keeps(dns_side(a,s),dns_side(b,s),s) && dns_keeps(dns_side(b,s),dns_side(c,s),s));
            }
        },
        (State::Flow(a),State::Flow(b),State::Flow(c)) => {
            assert(a.calls.is_prefix_of(c.calls));
            if a.next == c.next && c.live is Some {
                assert(a.live.unwrap().orig.tcp.observed.subset_of(c.live.unwrap().orig.tcp.observed));
                assert(a.live.unwrap().resp.tcp.observed.subset_of(c.live.unwrap().resp.tcp.observed));
            }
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
