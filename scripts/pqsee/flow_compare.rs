// Compiled by rustc, separately from the verified crate. `real` is PQSee's own tcp.rs with its
// bounded.rs, connection.rs and dnsside.rs. The parsers are replaced by ones that record what they
// get, and `snapshot`, added to a copy of tcp.rs, shows the state of a connection.
use capture::ports::pqsee::capture::flow::{Event, Segment as PortSegment};
use capture::ports::pqsee::coupling::{DnsPort, FlowPort};
use std::collections::BTreeMap;
use std::net::IpAddr;

mod real {
    use std::net::IpAddr;
    pub struct ConnInfo { pub uid: String, pub orig_h: IpAddr, pub orig_p: u16, pub resp_h: IpAddr, pub resp_p: u16 }
    impl ConnInfo { pub fn ends(&self) -> (IpAddr, u16, IpAddr, u16) { (self.orig_h, self.orig_p, self.resp_h, self.resp_p) } }
    #[derive(Clone, Copy)]
    pub struct Features { pub extended: bool }
    #[derive(Clone, Copy)]
    pub struct ZeekVersion;
    impl ZeekVersion { pub fn is_compat(self) -> bool { false } }
    /// Which parser, connection, side and bytes.
    #[derive(Default)]
    pub struct Sink { pub log: Vec<(char, String, bool, Vec<u8>)> }
    pub struct Ctx<'a> { pub now: f64, pub conn: &'a ConnInfo, pub sink: &'a mut Sink, pub size: u64 }
    macro_rules! parser {
        ($module:ident, $name:ident, $letter:expr) => {
            pub mod $module {
                use super::*;
                #[derive(Default)]
                pub struct $name { stopped: bool }
                #[allow(dead_code)]
                impl $name {
                    pub fn new(_: ZeekVersion, _: Features) -> Self { Self::default() }
                    pub fn starttls(_: ZeekVersion, _: Features, _: &'static str) -> Self { Self::default() }
                }
                impl super::tcp::Analyzer for $name {
                    fn deliver(&mut self, ctx: &mut Ctx, is_orig: bool, data: &[u8]) -> std::io::Result<()> {
                        ctx.sink.log.push(($letter, ctx.conn.uid.clone(), is_orig, data.to_vec()));
                        // Some bytes end a TLS or SSH parser, as an error in the protocol does.
                        self.stopped |= $letter != 'd' && data.contains(&0xEE);
                        Ok(())
                    }
                    fn finish(&mut self, ctx: &mut Ctx) -> std::io::Result<()> {
                        ctx.sink.log.push(('e', ctx.conn.uid.clone(), true, vec![]));
                        Ok(())
                    }
                    fn active(&self) -> bool { !self.stopped }
                }
                pub fn is_dns_port(port: u16) -> bool { matches!(port, 53 | 5353) }
            }
        };
    }
    parser!(tls, Tls, 't');
    parser!(ssh, Ssh, 's');
    parser!(dns, DnsTcp, 'd');
    pub mod decode {
        use std::net::IpAddr;
        pub struct Segment<'a> {
            pub src: IpAddr, pub dst: IpAddr, pub sport: u16, pub dport: u16, pub seq: u32, pub flags: u8, pub payload: &'a [u8],
        }
        pub const FIN: u8 = 1;
        pub const SYN: u8 = 2;
        pub const RST: u8 = 4;
        pub const ACK: u8 = 16;
        pub fn micros(t: f64) -> i64 { (t * 1e6) as i64 }
    }
    #[path = "bounded.rs"] pub mod bounded;
    #[path = "connection.rs"] pub mod connection;
    #[path = "dnsside.rs"] pub mod dnsside;
    #[path = "tcp.rs"] pub mod tcp;
}
use real::decode::{Segment, ACK, FIN, RST, SYN};
use real::{Features, Sink, ZeekVersion};

#[derive(Clone)]
struct Packet { ts: f64, from_a: bool, flags: u8, seq: u32, data: Vec<u8>, over: bool }

#[derive(Default)]
struct Seen { packets: u64, reused: u64, expired: u64, data: u64, fed: u64, skipped: u64, waited: u64, given_up: u64, joined: u64, stopped: u64 }

/// Runs one flow through both, after `others`: segments of other connections that fill the budget.
fn compare(ports: (u16, u16), extended: bool, lite: bool, others: &[(u16, u32, Vec<u8>)], packets: &[Packet], seen: &mut Seen) {
    let (a, b): (IpAddr, IpAddr) = ([10, 0, 0, 1].into(), [10, 0, 0, 2].into());
    let mut table = real::tcp::Table::new(ZeekVersion, Features { extended }, 1000, lite);
    let mut sink = Sink::default();
    for (port, seq, data) in others {
        let flags = if data.is_empty() { SYN } else { ACK };
        table.packet(packets[0].ts, &Segment { src: a, dst: b, sport: *port, dport: 443, seq: *seq, flags, payload: data }, &mut sink).unwrap();
    }
    let base = table.connections();
    let parsed = table.parsed();
    let k = real::tcp::key(a, ports.0, b, ports.1);
    let mut port = FlowPort::new(extended);
    let mut dns: Option<DnsPort> = None;
    let mut streams: BTreeMap<(u64, bool), Vec<u8>> = BTreeMap::new();
    let (mut uids, mut open): (Vec<String>, Option<u64>) = (vec![], None);
    let mut total = 0u64;
    for p in packets {
        seen.packets += 1;
        let (src, dst, sport, dport) = if p.from_a { (a, b, ports.0, ports.1) } else { (b, a, ports.1, ports.0) };
        let seg = Segment { src, dst, sport, dport, seq: p.seq, flags: p.flags, payload: &p.data };
        // The timers, which `packet` runs first.
        let was_open = table.snapshot(&k).is_some();
        table.advance(p.ts, &mut sink).unwrap();
        if was_open && table.snapshot(&k).is_none() {
            seen.expired += 1;
            assert!(matches!(port.expire()[..], [Event::End(id)] if Some(id) == open));
            open = None;
        }
        let before = table.snapshot(&k);
        let mark = sink.log.len();
        table.packet(p.ts, &seg, &mut sink).unwrap();
        let after = table.snapshot(&k);
        let created = after.as_ref().is_some_and(|n| before.as_ref().is_none_or(|o| o.uid != n.uid));
        let events = port.packet(&PortSegment {
            from_a: p.from_a, syn: p.flags & SYN != 0, ack: p.flags & ACK != 0, fin: p.flags & FIN != 0, rst: p.flags & RST != 0,
            seq: p.seq, payload: &p.data, likely_server: real::tcp::likely_server(&seg),
            recent: before.as_ref().is_some_and(|s| p.ts - s.last <= 1.0),
            wanted: created || before.as_ref().is_some_and(|s| s.wants),
            still_wanted: after.as_ref().is_some_and(|s| s.wants), over_budget: p.over,
        });
        // The same connections open and end.
        let mut data = Vec::new();
        for (i, event) in events.iter().enumerate() {
            match event {
                Event::End(id) => {
                    assert!(i == 0 && open == Some(*id) && created && before.is_some());
                    seen.reused += 1;
                    open = None;
                }
                Event::Open(id, orig_a) => {
                    assert!(created && open.is_none() && *id == uids.len() as u64 && *orig_a == (after.as_ref().unwrap().orig == (a, ports.0)));
                    open = Some(*id);
                    uids.push(after.as_ref().unwrap().uid.clone());
                    dns = Some(DnsPort::new());
                }
                Event::Data(id, orig, bytes) => {
                    assert_eq!(open, Some(*id));
                    total += bytes.len() as u64;
                    streams.entry((*id, *orig)).or_default().extend(bytes);
                    data.push((*orig, bytes.clone()));
                }
            }
        }
        assert_eq!(table.connections() - base, uids.len() as u64);
        assert_eq!(table.parsed() - parsed, total);
        assert_eq!(after.is_some(), port.core.conn.is_some());
        let (Some(x), Some(y)) = (&after, &port.core.conn) else { continue };
        // The same facts and streams.
        let side = |s: &capture::ports::pqsee::capture::connection::Side| (s.first, s.from_syn, s.established, s.fin);
        assert_eq!(x.facts, (side(&y.facts.orig), side(&y.facts.resp), y.facts.partial, y.facts.closing));
        for (e, f) in x.sides.iter().zip([&y.orig, &y.resp]) {
            assert_eq!((e.next_seq, e.next, e.size, e.lost, e.pending_bytes, &e.pending),
                (f.next_seq, f.next, f.size, f.lost, f.pending_bytes, &f.pending));
        }
        if let Some(o) = before.as_ref().filter(|_| !created) {
            seen.joined += u64::from(p.flags & (SYN | ACK) == SYN && (o.facts.0.0.is_none() || o.facts.1.0.is_none()));
        }
        seen.waited += u64::from(x.sides.iter().any(|e| e.pending_bytes > 0));
        seen.given_up += u64::from(p.over && x.sides.iter().any(|e| e.lost));
        seen.stopped += u64::from(!x.wants);
        seen.data += data.len() as u64;
        // A TLS parser on its own port gets the stream of its connection and nothing else.
        if !x.facts.2 && x.orig.1 != 443 && ports.1 == 443 && x.wants {
            for orig in [false, true] {
                let got: Vec<u8> = sink.log.iter().filter(|l| l.0 == 't' && l.1 == x.uid && l.2 == orig).flat_map(|l| l.3.clone()).collect();
                let want = streams.get(&(open.unwrap(), orig)).cloned().unwrap_or_default();
                assert!(want.starts_with(&got));
                assert!(got == want || sink.log.iter().any(|l| l.0 == 't' && l.1 == x.uid && l.3.contains(&0xEE)));
            }
        }
        // The DNS parser gets the same bytes.
        if extended && matches!(x.resp_p, 53 | 5353) && (x.dns || before.as_ref().is_some_and(|o| o.dns) || created) && (!x.facts.2 || extended) {
            let port = dns.as_mut().unwrap();
            let mut want = Vec::new();
            for (orig, bytes) in data {
                match port.deliver(orig, y.facts.from_start(orig), bytes) {
                    Some(bytes) => want.push((orig, bytes)),
                    None => seen.skipped += 1,
                }
            }
            let got: Vec<_> = sink.log[mark..].iter().filter(|l| l.0 == 'd' && l.1 == x.uid).map(|l| (l.2, l.3.clone())).collect();
            seen.fed += got.len() as u64;
            assert_eq!(got, want);
        }
    }
}

fn main() {
    let mut seen = Seen::default();
    let mut sequences = 0;
    let p = |ts: f64, from_a: bool, flags: u8, seq: u32, data: &[u8]| Packet { ts, from_a, flags, seq, data: data.to_vec(), over: false };
    let query = [0u8, 30, 0x12, 0x34, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18];
    let answer = { let mut a = query; a[4] = 0x81; a };
    let mut fixed: Vec<((u16, u16), Vec<Packet>)> = vec![
        // The same ports three times: after both FINs, after an RST, and with another first number.
        ((50000, 443), vec![p(0.0, true, SYN, 9, b""), p(0.1, false, SYN | ACK, 99, b""), p(0.2, true, ACK, 10, b"one"), p(0.3, true, FIN | ACK, 13, b""),
            p(0.4, false, FIN | ACK, 100, b""), p(0.5, true, SYN, 9, b""), p(0.6, true, ACK, 10, b"two"), p(0.7, false, RST, 7, b""),
            p(0.8, true, SYN, 9, b""), p(0.9, true, SYN, 9, b""), p(1.0, true, SYN, 500, b""), p(1.1, true, ACK, 501, b"four")]),
        // Crossing SYNs within a second, and later. The former server opens the next connection.
        ((50000, 443), vec![p(0.0, true, SYN, 9, b""), p(0.5, false, SYN, 70, b""), p(0.6, true, ACK, 10, b"x"), p(0.7, false, SYN, 70, b""), p(0.8, false, SYN, 90, b"")]),
        ((50000, 443), vec![p(0.0, true, SYN, 9, b""), p(5.0, false, SYN, 70, b""), p(5.1, false, ACK, 71, b"y")]),
        // The SYN-ACK first, then its SYN; and the same with data of the server before the SYN.
        ((50000, 8443), vec![p(0.0, false, SYN | ACK, 99, b""), p(0.1, true, SYN, 9, b""), p(0.2, true, ACK, 10, b"z")]),
        ((50000, 8443), vec![p(0.0, false, SYN | ACK, 99, b""), p(0.1, false, ACK, 100, b"d"), p(0.2, true, SYN, 9, b""), p(0.3, true, ACK, 10, b"z")]),
        // The timeouts, five seconds after the end and five minutes after the last packet.
        ((50000, 443), vec![p(0.0, true, SYN, 9, b""), p(0.1, true, RST, 10, b""), p(6.0, true, ACK, 10, b"late"), p(400.0, true, ACK, 14, b"later")]),
    ];
    // DNS over TCP with and without the SYNs, split at each place.
    for split in 0..=query.len() {
        for syn in 0..4u8 {
            let mut packets = Vec::new();
            if syn & 1 != 0 { packets.push(p(0.0, true, SYN, 9, b"")); }
            if syn & 2 != 0 { packets.push(p(0.0, false, SYN | ACK, 99, b"")); }
            for (from_a, seq, bytes) in [(true, 10u32, &query), (false, 100, &answer)] {
                packets.push(p(0.1, from_a, ACK, seq, &bytes[..split]));
                packets.push(p(0.2, from_a, ACK, seq + split as u32, &bytes[split..]));
                packets.push(p(0.3, from_a, ACK, seq + bytes.len() as u32, &bytes[..]));
            }
            // The answer cut at its start.
            let mut cut = packets.clone();
            for packet in &mut cut { if packet.data.len() > 3 { packet.data.drain(..3); packet.seq += 3; } }
            fixed.push(((50000, 53), packets));
            fixed.push(((50000, 53), cut));
        }
    }
    for (ports, packets) in &fixed {
        for extended in [false, true] {
            compare(*ports, extended, false, &[], packets, &mut seen);
            sequences += 1;
        }
    }
    // Over the budget of all connections: the waiting side is given up, the other goes on.
    let others = [(40001u16, 5u32, vec![]), (40001, 900, vec![1; 4_000_000]), (40002, 5, vec![]), (40002, 900, vec![1; 4_000_000])];
    let mut packets = vec![p(0.0, true, SYN, 9, b""), p(0.1, false, SYN | ACK, 99, b""), p(0.2, true, ACK, 20, &[2; 400_000]),
        p(0.3, true, ACK, 10, &[3; 10]), p(0.4, false, ACK, 100, b"on")];
    packets[2].over = true;
    compare((50000, 443), true, true, &others, &packets, &mut seen);
    sequences += 1;

    let mut seed = 987654321u64;
    let mut rand = move || { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; seed };
    for i in 0..4000 {
        let ports = [(50000, 443), (50000, 53), (50000, 22), (50000, 8443), (443, 53), (443, 443)][rand() as usize % 6];
        let bases = [if i % 2 == 0 { u32::MAX - 5 } else { rand() as u32 }, rand() as u32];
        let mut ts = 1000.0;
        let mut packets = Vec::new();
        for _ in 0..30 {
            ts += [0.0, 0.01, 0.3, 0.9, 1.5, 6.0, 400.0][[0, 1, 2, 1, 1, 3, 1, 2, 4, 1, 5, 0, 1, 1, 2, 6][rand() as usize % 16]];
            let from_a = rand() % 2 == 0;
            let flags = [SYN, SYN | ACK, ACK, ACK, ACK, ACK, ACK, ACK, ACK | FIN, RST, ACK, SYN | FIN, 0, ACK, SYN, ACK][rand() as usize % 16];
            let base = bases[usize::from(from_a)].wrapping_add(if rand() % 9 == 0 { 1000 } else { 0 });
            let offset = if flags & SYN != 0 { 0 } else { 1 + rand() as u32 % 24 };
            let mut data: Vec<u8> = (0..rand() % 14).map(|_| if rand() % 40 == 0 { 0xEE } else { rand() as u8 % 8 }).collect();
            if flags & SYN != 0 && rand() % 8 != 0 { data.clear(); }
            // Often the bytes of one DNS stream, so that a side can be recognized.
            if rand() % 3 != 0 && flags & SYN == 0 {
                let bytes = if from_a { &query } else { &answer };
                let at = offset as usize - 1;
                data = bytes[at..(at + data.len()).min(bytes.len())].to_vec();
            }
            packets.push(Packet { ts, from_a, flags, seq: base.wrapping_add(offset), data, over: false });
        }
        compare(ports, i % 4 != 3, false, &[], &packets, &mut seen);
        sequences += 1;
    }
    let s = &seen;
    // Each path was taken.
    for n in [s.reused, s.expired, s.data, s.fed, s.skipped, s.waited, s.given_up, s.joined, s.stopped] { assert!(n > 0); }
    println!("Matched {sequences} flows with {} packets: {} connections replaced, {} timed out, {} chunks, {} DNS deliveries, {} chunks held or skipped, {} packets with waiting bytes, {} joining SYNs, {} without a parser",
        s.packets, s.reused, s.expired, s.data, s.fed, s.skipped, s.waited, s.joined, s.stopped);
}
