// Compiled by rustc, separately from the verified crate. `real` is PQSee's own ike.rs with its
// bounded.rs, ikewire.rs and negotiation.rs. It reads bytes, and its log is kept as fields.
// Each message has its own number, so that a record shows which messages it is from.
use capture::ports::pqsee::capture::ike::{Line, Message};
use capture::ports::pqsee::coupling::IkePort;
use std::net::IpAddr;

mod real {
    use std::collections::BTreeMap;
    use std::net::IpAddr;
    pub struct ConnInfo { pub uid: String, pub orig_h: IpAddr, pub orig_p: u16, pub resp_h: IpAddr, pub resp_p: u16 }
    impl ConnInfo {
        pub fn header(&self, line: &mut json::JsonLine, ts: f64) { line.ts = ts; line.fields.insert("orig_h".into(), self.orig_h.to_string()); }
    }
    pub enum Kind { Ike }
    #[derive(Default)]
    pub struct Sink { pub log: Vec<(f64, BTreeMap<String, String>)> }
    impl Sink {
        pub fn write(&mut self, _: Kind, ts: f64, line: &json::JsonLine) -> std::io::Result<()> {
            assert_eq!(ts, line.ts);
            self.log.push((ts, line.fields.clone()));
            Ok(())
        }
    }
    pub mod json {
        #[derive(Default)]
        pub struct JsonLine { pub ts: f64, pub fields: super::BTreeMap<String, String> }
        impl JsonLine {
            pub fn new() -> Self { Self::default() }
            pub fn int(&mut self, k: &str, v: i128) { self.fields.insert(k.into(), v.to_string()); }
            pub fn str(&mut self, k: &str, v: &str) { self.fields.insert(k.into(), v.into()); }
            pub fn bool(&mut self, k: &str, v: bool) { self.fields.insert(k.into(), v.to_string()); }
            pub fn counts(&mut self, k: &str, v: &[u64]) { self.fields.insert(k.into(), format!("{v:?}")); }
            pub fn list(&mut self, k: &str, v: &[String]) { self.fields.insert(k.into(), v.join(",")); }
        }
    }
    pub mod decode {
        use std::net::IpAddr;
        pub struct Segment<'a> { pub src: IpAddr, pub dst: IpAddr, pub sport: u16, pub dport: u16, pub payload: &'a [u8] }
        pub fn micros(t: f64) -> i64 { (t * 1e6) as i64 }
    }
    pub mod tcp {
        use std::net::IpAddr;
        pub type Key = ((IpAddr, u16), (IpAddr, u16));
        pub fn key(a: IpAddr, p: u16, b: IpAddr, q: u16) -> Key { if (a, p) < (b, q) { ((a, p), (b, q)) } else { ((b, q), (a, p)) } }
        pub fn uid(n: u64, _: &Key, _: f64) -> String { n.to_string() }
    }
    #[path = "bounded.rs"] pub mod bounded;
    #[path = "ikewire.rs"] pub mod ikewire;
    #[path = "negotiation.rs"] pub mod negotiation;
    #[path = "ike.rs"] pub mod ike;
}
use real::{decode::Segment, ike::IkeTable, Sink};

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 }
    fn below(&mut self, n: u64) -> u64 { (self.next() >> 11) % n }
    fn one_in(&mut self, n: u64) -> bool { self.below(n) == 0 }
}

/// Number `id` is among the methods of a request, and the PRF of a response.
#[derive(Clone)]
struct Note { response: bool, proposals: usize, methods: Vec<u16>, share: Option<(u16, usize)>, id: u16 }

impl Note {
    fn port(&self) -> Message {
        Message { response: self.response, proposals: self.proposals, methods: self.methods.clone(), share: self.share, data: self.id.to_be_bytes().to_vec() }
    }
    fn bytes(&self) -> Vec<u8> {
        let mut parts: Vec<(u8, Vec<u8>)> = vec![];
        let mut sa = vec![];
        for n in 0..self.proposals {
            // The methods are those of all proposals together.
            let list: Vec<(u8, u16)> = std::iter::once((2u8, self.id)).chain(self.methods.iter().filter(|_| n == 0).map(|m| (4u8, *m))).collect();
            let body: Vec<u8> = list.iter().flat_map(|(kind, m)| [&[3, 0, 0, 8, *kind, 0][..], &m.to_be_bytes()].concat()).collect();
            sa.extend([2, 0]);
            sa.extend((8 + body.len() as u16).to_be_bytes());
            sa.extend([n as u8 + 1, 1, 0, list.len() as u8]);
            sa.extend(body);
        }
        if !sa.is_empty() { parts.push((33, sa)); }
        if let Some((method, size)) = self.share { parts.push((34, [&method.to_be_bytes()[..], &[0, 0], &vec![7; size]].concat())); }
        let mut out = vec![0, 0, 0, 0, 0, 0, 0, 9];
        out.extend([if self.response { 5 } else { 0 }; 8]);
        out.extend([parts.first().map_or(0, |p| p.0), 0x20, 34, if self.response { 0x20 } else { 8 }, 0, 0, 0, 0]);
        out.extend((28 + parts.iter().map(|p| 4 + p.1.len() as u32).sum::<u32>()).to_be_bytes());
        for (n, (_, body)) in parts.iter().enumerate() {
            out.extend([parts.get(n + 1).map_or(0, |p| p.0), 0]);
            out.extend((4 + body.len() as u16).to_be_bytes());
            out.extend(body);
        }
        out
    }
}

/// Both records, if any, show the same two messages.
fn check(port: Option<Line>, log: &[(f64, std::collections::BTreeMap<String, String>)], notes: &[(f64, Note)], seen: &mut [u64; 6]) {
    assert_eq!(log.len(), port.is_some() as usize, "records");
    let Some(line) = port else { return };
    let number = |m: &Message| u16::from_be_bytes([m.data[0], m.data[1]]);
    let find = |id: u16| notes.iter().find(|n| n.1.id == id).unwrap();
    let (ts, row) = &log[0];
    let (at, response) = find(number(&line.response));
    assert!(response.response && at == ts);
    assert_eq!(row["prf"], response.id.to_string());
    assert_eq!(row["key_exchange"], response.methods[0].to_string());
    assert_eq!(row.get("responder_key_bytes"), response.share.map(|s| s.1.to_string()).as_ref());
    assert_eq!(row["orig_h"], "10.0.0.1");
    seen[1] += 1;
    match &line.request {
        None => { seen[2] += 1; assert!(!row.contains_key("initiator_key_exchanges")); }
        Some(m) => {
            let request = &find(number(m)).1;
            assert!(!request.response);
            assert_eq!(row["initiator_key_exchanges"], format!("{:?}", request.methods));
            let fits = request.share.is_none_or(|s| s.0 == response.methods[0]);
            seen[3] += !fits as u64;
            assert_eq!(row.get("initiator_key_bytes"), request.share.filter(|_| fits).map(|s| s.1.to_string()).as_ref());
        }
    }
}

fn main() {
    let (a, b): (IpAddr, IpAddr) = ([10, 0, 0, 1].into(), [10, 0, 0, 2].into());
    let mut r = Rng(0x9E37_79B9_7F4A_7C15);
    // Messages, records, without a request, with a request that was refused, ended by the clock, forgotten.
    let mut seen = [0u64; 6];
    let runs = 200_000;
    for _ in 0..runs {
        let (mut table, mut sink) = (IkeTable::new(100, 0), Sink::default());
        let mut port = IkePort::new();
        let mut notes: Vec<(f64, Note)> = vec![];
        let (mut now, mut due, mut open) = (1000.0f64, 0.0f64, false);
        for n in 0..1 + r.below(9) {
            now += [0.0, 0.1, 0.3, 0.7, 1.2, 62.0][r.below(6) as usize] + r.below(1000) as f64 / 9973.0;
            let response = r.one_in(2);
            let id = 2000 + n as u16;
            let methods: Vec<u16> = if response { (0..[1, 1, 1, 0, 2][r.below(5) as usize]).map(|k| 19 + k + r.below(2) as u16).collect() } else { vec![19, 20, id] };
            let mut methods = methods;
            methods.dedup();
            let share = (!r.one_in(6)).then(|| (if response { methods.first().copied().unwrap_or(19) } else { 19 + r.below(2) as u16 }, 100 + n as usize));
            let mut note = Note { response, proposals: if response { [1, 1, 1, 0, 2][r.below(5) as usize] } else { 1 }, methods, share, id };
            if note.proposals == 0 { note.methods.clear(); }
            // The timers of the table, which `datagram` runs first.
            let mark = sink.log.len();
            table.advance(now, &mut sink).unwrap();
            if open && now >= due {
                if port.core.progress.waits() {
                    check(port.end(), &sink.log[mark..], &notes, &mut seen);
                    due = now + 60.0;
                    seen[4] += 1;
                } else {
                    port = IkePort::new();
                    seen[5] += 1;
                }
            }
            assert!(sink.log.len() == mark || due == now + 60.0);
            let mark = sink.log.len();
            notes.push((now, note.clone()));
            let (src, dst) = if response { (b, a) } else { (a, b) };
            assert!(table.datagram(now, &Segment { src, dst, sport: 500, dport: 500, payload: &note.bytes() }, &mut sink).unwrap());
            let waited = port.core.progress.waits();
            check(port.datagram(note.port()), &sink.log[mark..], &notes, &mut seen);
            if !port.core.progress.waits() { due = now + 60.0; } else if !waited { due = now + 1.0; }
            open = true;
            seen[0] += 1;
        }
        let mark = sink.log.len();
        table.finish(&mut sink).unwrap();
        check(port.end(), &sink.log[mark..], &notes, &mut seen);
    }
    assert!(seen.iter().all(|n| *n > 1000), "{seen:?}");
    println!("matched {runs} IKE negotiations with {} messages and {} records ({} without a request, {} next to a refused request, {} after the wait, {} forgotten)",
        seen[0], seen[1], seen[2], seen[3], seen[4], seen[5]);
}
