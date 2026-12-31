//! PQSee capture/ike.rs, the messages of one IKEv2 negotiation, Apache-2.0. See port-audit.md.
use super::negotiation::{Event, Progress, next};
use super::std_ops::copy_bytes;
use vstd::prelude::*;
use crate::protocol::Pqsee::model::*;

verus! {

/// What the decision needs of an IKE_SA_INIT message. `others` stands for the additional methods, the
/// cipher, the PRF and the integrity algorithm, and `data` for the other fields.
pub struct Message {
    pub response: bool,
    pub proposals: usize,
    pub methods: Vec<u16>,
    pub others: u64,
    pub share: Option<(u16, usize)>,
    pub data: Vec<u8>,
    pub offers: bool,
    pub complete: bool,
    pub length: u32,
    pub size: usize,
}
/// `self.methods == other.methods`
fn same(a: &Vec<u16>, b: &Vec<u16>) -> (r: bool)
    ensures r == (a@ == b@),
{
    if a.len() != b.len() { return false; }
    let mut n = 0;
    while n < a.len()
        invariant n <= a.len(), a.len() == b.len(), forall|i: int| 0 <= i < n ==> a@[i] == b@[i],
        decreases a.len() - n,
    {
        if a[n] != b[n] { return false; }
        n += 1;
    }
    assert(a@ =~= b@);
    true
}
impl Message {
    pub open spec fn view(self) -> Note {
        Note { proposals: self.proposals, methods: self.methods@, others: self.others, share: self.share, data: self.data@,
            offers: self.offers, complete: self.complete, length: self.length, seen: self.size }
    }
    fn copy(&self) -> (r: Message)
        ensures r@ == self@,
    {
        let mut methods: Vec<u16> = Vec::new();
        let mut n = 0;
        while n < self.methods.len()
            invariant n <= self.methods.len(), methods@ =~= self.methods@.take(n as int),
            decreases self.methods.len() - n,
        {
            methods.push(self.methods[n]);
            n += 1;
        }
        assert(methods@ =~= self.methods@);
        Message { response: self.response, proposals: self.proposals, methods, others: self.others, share: self.share, data: copy_bytes(&self.data),
            offers: self.offers, complete: self.complete, length: self.length, size: self.size }
    }
    fn copy_of(&self, other: &Message) -> (r: bool)
        ensures r == copies(self@, other@),
    {
        let shares = match (self.share, other.share) { (Some((m, a)), Some((n, b))) => m == n && a == b, _ => true };
        self.length == other.length && shares && (!self.offers || !other.offers || (same(&self.methods, &other.methods) && self.others == other.others))
    }
}
pub open spec fn note(m: Option<Message>) -> Option<Note> { match m { Some(x) => Some(x@), None => None } }
pub open spec fn notes(h: Seq<Message>) -> Seq<Note> { Seq::new(h.len(), |i: int| h[i]@) }

/// What `log` writes: the response, the request that it answers, and the last request, which is there for
/// its offers if none of them fits.
pub struct Line { pub request: Option<Message>, pub last: Option<Message>, pub response: Message }
pub open spec fn line(r: Option<Line>) -> Option<Record> {
    match r { Some(x) => Some(Record { request: note(x.request), last: note(x.last), response: x.response@ }), None => None }
}

pub const MAX_REQUESTS: usize = 8;

pub struct Request { pub asked: Vec<Message>, pub answer: Option<Message>, pub progress: Progress }

impl Request {
    /// The code holds the different requests, the response that waits, and how far the negotiation is.
    pub open spec fn well(self, q: Ike) -> bool {
        &&& notes(self.asked@) == held(q.requests)
        &&& note(self.answer) == waiting(q)
        &&& self.progress == (if q.written.len() > 0 { Progress::Written }
            else if accepted(q.responses) is Some { Progress::Waiting } else { Progress::Open })
        &&& q.written.len() > 0 ==> accepted(q.responses) is Some
    }

    pub fn new() -> (r: Self)
        ensures r.well(Ike { requests: seq![], responses: seq![], written: seq![] }),
    {
        let r = Request { asked: Vec::new(), answer: None, progress: Progress::Open };
        assert(notes(r.asked@) =~= held(seq![]));
        r
    }

    fn ask(&mut self, message: Message)
        ensures notes(self.asked@) == keep(notes(old(self).asked@), message@), self.answer == old(self).answer, self.progress == old(self).progress,
    {
        let ghost h = notes(self.asked@);
        let ghost m = message@;
        let mut at = 0;
        assert(h.skip(0) =~= h);
        while at < self.asked.len() && !message.copy_of(&self.asked[at])
            invariant at <= self.asked.len(), h == notes(self.asked@), m == message@, place(h, m) == at + place(h.skip(at as int), m),
                self.answer == old(self).answer, self.progress == old(self).progress, h == notes(old(self).asked@),
            ensures at <= self.asked.len(), place(h, m) == at,
            decreases self.asked.len() - at,
        {
            proof { assert(h.skip(at as int).drop_first() =~= h.skip(at + 1)); }
            at += 1;
        }
        if at < self.asked.len() {
            if message.size > self.asked[at].size {
                self.asked.set(at, message);
                assert(notes(self.asked@) =~= h.update(at as int, m));
            }
        } else {
            if self.asked.len() >= MAX_REQUESTS {
                self.asked.remove(0);
                assert(notes(self.asked@) =~= h.remove(0));
            }
            let ghost before = notes(self.asked@);
            self.asked.push(message);
            assert(notes(self.asked@) =~= before.push(m));
        }
    }

    /// The last request with a key for the method of the response, or without `answer` the last one that has no key.
    fn last_that(&self, answer: Option<&Message>) -> (r: Option<usize>)
        ensures match r { Some(i) => i < self.asked.len() && last_that(notes(self.asked@), match answer { Some(x) => Some(x@), None => None }) == Some(self.asked@[i as int]@),
            None => last_that(notes(self.asked@), match answer { Some(x) => Some(x@), None => None }) is None },
    {
        let ghost h = notes(self.asked@);
        let ghost x: Option<Note> = match answer { Some(x) => Some(x@), None => None };
        let mut n = self.asked.len();
        assert(h.take(n as int) =~= h);
        while n > 0
            invariant n <= self.asked.len(), h == notes(self.asked@), x == (match answer { Some(x) => Some(x@), None => None::<Note> }),
                last_that(h, x) == last_that(h.take(n as int), x),
            decreases n,
        {
            let takes = match (answer, self.asked[n - 1].share) {
                (Some(answer), Some((method, _))) => answer.methods.len() > 0 && answer.methods[0] == method,
                (None, None) => true,
                _ => false,
            };
            assert(h.take(n as int).last() == self.asked@[n - 1]@);
            if takes { return Some(n - 1); }
            assert(h.take(n as int).drop_last() =~= h.take(n - 1));
            n -= 1;
        }
        None
    }

    fn answered(&self, answer: &Message) -> (r: Option<&Message>)
        ensures (match r { Some(m) => Some(m@), None => None }) == answered(notes(self.asked@), answer@),
    {
        match self.last_that(Some(answer)) {
            Some(i) => Some(&self.asked[i]),
            None => match self.last_that(None) { Some(i) => Some(&self.asked[i]), None => None },
        }
    }

    fn ready(&self, answer: &Message) -> (r: bool)
        ensures r == ready(notes(self.asked@), answer@),
    {
        answer.complete && match self.answered(answer) { Some(asked) => asked.complete, None => false }
    }

    fn on(&mut self, event: Event, response: Option<Message>) -> (r: Option<Line>)
        requires next(old(self).progress, event).1.keep ==> response is Some,
            next(old(self).progress, event).1.write && !next(old(self).progress, event).1.keep ==> old(self).answer is Some,
        ensures ({
            let (progress, action) = next(old(self).progress, event);
            let kept = if action.keep { note(response) } else { note(old(self).answer) };
            &&& self.progress == progress && self.asked == old(self).asked
            &&& note(self.answer) == if action.write { None } else { kept }
            &&& line(r) == if action.write { Some(record(notes(old(self).asked@), kept.unwrap())) } else { None }
        }),
    {
        let action = self.progress.step(event);
        if action.keep {
            self.answer = response;
        }
        if action.write { self.log() } else { None }
    }

    fn log(&mut self) -> (r: Option<Line>)
        requires old(self).answer is Some,
        ensures self.answer is None, self.asked == old(self).asked, self.progress == old(self).progress,
            line(r) == Some(record(notes(old(self).asked@), old(self).answer.unwrap()@)),
    {
        let response = match self.answer.take() { Some(m) => m, None => return None };
        let request = match self.answered(&response) { Some(m) => Some(m.copy()), None => None };
        let last = if self.asked.len() > 0 { Some(self.asked[self.asked.len() - 1].copy()) } else { None };
        Some(Line { request, last, response })
    }

    /// `IkeTable::datagram` for one negotiation, after the parser.
    pub(in crate::ports::pqsee) fn datagram(&mut self, message: Message, Ghost(q): Ghost<Ike>) -> (r: (Option<Line>, Ghost<Ike>))
        requires old(self).well(q),
        ensures self.well(r.1@), ike_step(q, r.1@, Msg::Note(message.response, message@), line(r.0)),
    {
        let ghost m = message@;
        if message.response {
            let ghost seen = Ike { responses: q.responses.push(m), ..q };
            proof { pushed(q.responses, m); }
            let accepts = message.proposals == 1 && message.methods.len() == 1;
            let better = accepts && match &self.answer { Some(held) => message.size > held.size && message.copy_of(held), None => false };
            let fits = self.ready(&message);
            let r = self.on(Event::Response { accepts, better, fits }, Some(message));
            let ghost after = Ike { written: q.written + gained(line(r)), ..seen };
            (r, Ghost(after))
        } else {
            let ghost seen = Ike { requests: q.requests.push(m), ..q };
            proof { assert(q.requests.push(m).drop_last() =~= q.requests); }
            self.ask(message);
            let fits = match &self.answer { Some(answer) => self.ready(answer), None => false };
            let r = self.on(Event::Request { fits }, None);
            let ghost after = Ike { written: q.written + gained(line(r)), ..seen };
            (r, Ghost(after))
        }
    }

    /// The wait is over: `IkeTable::advance`, `finish`, or a full table.
    pub(in crate::ports::pqsee) fn end(&mut self, Ghost(q): Ghost<Ike>) -> (r: (Option<Line>, Ghost<Ike>))
        requires old(self).well(q),
        ensures self.well(r.1@), ike_step(q, r.1@, Msg::Finish, line(r.0)),
    {
        let r = self.on(Event::End, None);
        let ghost after = Ike { written: q.written + gained(line(r)), ..q };
        (r, Ghost(after))
    }
}

proof fn pushed(xs: Seq<Note>, x: Note)
    ensures accepted(xs.push(x)) == if taken(accepted(xs), x) { Some(x) } else { accepted(xs) },
{ assert(xs.push(x).drop_last() =~= xs); }
} // verus!
