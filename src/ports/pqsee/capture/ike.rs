//! PQSee capture/ike.rs, the messages of one IKEv2 negotiation, Apache-2.0. See port-audit.md.
use super::negotiation::{Event, Progress, next};
use super::std_ops::copy_bytes;
use vstd::prelude::*;
use crate::protocol::Pqsee::model::*;

verus! {

/// What the decision needs of an IKE_SA_INIT message. `data` stands for the other fields.
pub struct Message {
    pub response: bool,
    pub proposals: usize,
    pub methods: Vec<u16>,
    pub share: Option<(u16, usize)>,
    pub data: Vec<u8>,
}
impl Message {
    pub open spec fn view(self) -> Note {
        Note { proposals: self.proposals, methods: self.methods@, share: self.share, data: self.data@ }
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
        Message { response: self.response, proposals: self.proposals, methods, share: self.share, data: copy_bytes(&self.data) }
    }
}
pub open spec fn note(m: Option<Message>) -> Option<Note> { match m { Some(x) => Some(x@), None => None } }

/// What `log` writes: the response, and the last request if there is one.
pub struct Line { pub request: Option<Message>, pub response: Message }
pub open spec fn line(r: Option<Line>) -> Option<Record> {
    match r { Some(x) => Some(Record { request: note(x.request), response: x.response@ }), None => None }
}

pub struct Request { pub message: Option<Message>, pub answer: Option<Message>, pub progress: Progress }

impl Request {
    /// The code holds the last request, the response that waits, and how far the negotiation is.
    pub open spec fn well(self, q: Ike) -> bool {
        &&& note(self.message) == latest(q.requests)
        &&& note(self.answer) == waiting(q)
        &&& self.progress == (if q.written.len() > 0 { Progress::Written }
            else if accepted(q.responses) is Some { Progress::Waiting } else { Progress::Open })
        &&& q.written.len() > 0 ==> accepted(q.responses) is Some
    }

    pub fn new() -> (r: Self)
        ensures r.well(Ike { requests: seq![], responses: seq![], written: seq![] }),
    { Request { message: None, answer: None, progress: Progress::Open } }

    fn matches(&self, answer: &Message) -> (r: bool)
        ensures r == fits(note(self.message), answer@),
    {
        match &self.message {
            None => false,
            Some(asked) => match asked.share {
                None => true,
                Some((method, _)) => answer.methods.len() > 0 && answer.methods[0] == method,
            },
        }
    }

    fn on(&mut self, event: Event, response: Option<Message>) -> (r: Option<Line>)
        requires next(old(self).progress, event).1.keep ==> response is Some,
            next(old(self).progress, event).1.write && !next(old(self).progress, event).1.keep ==> old(self).answer is Some,
        ensures ({
            let (progress, action) = next(old(self).progress, event);
            let held = if action.keep { note(response) } else { note(old(self).answer) };
            &&& self.progress == progress && self.message == old(self).message
            &&& note(self.answer) == if action.write { None } else { held }
            &&& line(r) == if action.write { Some(Record { request: note(old(self).message), response: held.unwrap() }) } else { None }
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
        ensures self.answer is None, self.message == old(self).message, self.progress == old(self).progress,
            line(r) == Some(Record { request: note(old(self).message), response: old(self).answer.unwrap()@ }),
    {
        let response = match self.answer.take() { Some(m) => m, None => return None };
        let request = match &self.message { Some(m) => Some(m.copy()), None => None };
        Some(Line { request, response })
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
            let fits = self.matches(&message);
            let r = self.on(Event::Response { accepts, fits }, Some(message));
            let ghost after = Ike { written: q.written + gained(line(r)), ..seen };
            (r, Ghost(after))
        } else {
            let ghost seen = Ike { requests: q.requests.push(m), ..q };
            self.message = Some(message);
            let fits = match &self.answer { Some(answer) => self.matches(answer), None => false };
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
    ensures accepted(xs.push(x)) == if accepted(xs) is Some { accepted(xs) } else if accepts(x) { Some(x) } else { None },
{ assert(xs.push(x).drop_last() =~= xs); }
} // verus!
