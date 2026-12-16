#[cfg(test)]
mod repro {
    use super::*;
    use crate::wire::{IpRepr, Ipv4Address, Ipv4Repr};
    use std::panic::{catch_unwind, AssertUnwindSafe};
    use std::vec;
    use std::vec::Vec;

    const LA: Ipv4Address = Ipv4Address::new(192, 168, 1, 1);
    const RA: Ipv4Address = Ipv4Address::new(192, 168, 1, 2);
    const LP: u16 = 80;
    const RP: u16 = 49500;

    #[derive(Debug, Clone, PartialEq)]
    struct Out {
        control: TcpControl,
        seq: TcpSeqNumber,
        ack: Option<TcpSeqNumber>,
        win: u16,
        payload: Vec<u8>,
    }

    impl Out {
        fn of(t: &TcpRepr) -> Out {
            Out { control: t.control, seq: t.seq_number, ack: t.ack_number, win: t.window_len, payload: t.payload.to_vec() }
        }
    }

    struct W {
        s: Socket<'static>,
        cx: Context,
    }

    impl W {
        fn new(tx: usize, rx: usize) -> W {
            let (iface, _, _) = crate::tests::setup(crate::phy::Medium::Ip);
            let mut s = Socket::new(SocketBuffer::new(vec![0; rx]), SocketBuffer::new(vec![0; tx]));
            s.set_ack_delay(None);
            W { s, cx: iface.inner }
        }

        fn at(&mut self, ms: i64) {
            self.cx.set_now(Instant::from_millis(ms));
        }

        /// The peer's segment arrives (the interface checked `accepts`).
        fn feed(&mut self, ms: i64, r: TcpRepr) -> Option<Out> {
            self.at(ms);
            let ip = IpRepr::Ipv4(Ipv4Repr {
                src_addr: RA,
                dst_addr: LA,
                next_header: IpProtocol::Tcp,
                payload_len: r.buffer_len(),
                hop_limit: 64,
            });
            assert!(self.s.accepts(&mut self.cx, &ip, &r), "segment not accepted");
            self.s.process(&mut self.cx, &ip, &r).map(|(_, t)| Out::of(&t))
        }

        /// The interface polls the socket for egress; the device takes the packet.
        fn poll(&mut self, ms: i64) -> Option<Out> {
            self.at(ms);
            let mut got = None;
            let _: Result<(), ()> = self.s.dispatch(&mut self.cx, |_, _, (_, t)| {
                got = Some(Out::of(&t));
                Ok(())
            });
            got
        }

    }

    fn seg(control: TcpControl, seq: i32, ack: Option<i32>, win: u16, payload: &[u8]) -> TcpRepr<'static> {
        TcpRepr {
            src_port: RP,
            dst_port: LP,
            control,
            seq_number: TcpSeqNumber(seq),
            ack_number: ack.map(TcpSeqNumber),
            window_len: win,
            window_scale: None,
            max_seg_size: None,
            sack_permitted: false,
            sack_ranges: [None, None, None],
            timestamp: None,
            payload: Vec::leak(payload.to_vec()),
        }
    }

    const PEER_ISN: i32 = 5000;

    /// A server socket in ESTABLISHED with `tx`/`rx` buffers: LISTEN, the peer's SYN, our SYN|ACK, the
    /// peer's ACK. Returns the socket and our ISN.
    fn established(tx: usize, rx: usize, peer_win: u16) -> (W, i32) {
        let mut w = W::new(tx, rx);
        w.s.listen(LP).unwrap();
        w.feed(0, seg(TcpControl::Syn, PEER_ISN, None, peer_win, &[]));
        let synack = w.poll(0).expect("SYN|ACK");
        assert_eq!(synack.control, TcpControl::Syn);
        let iss = synack.seq.0;
        w.feed(0, seg(TcpControl::None, PEER_ISN + 1, Some(iss + 1), peer_win, &[]));
        assert_eq!(w.s.state(), State::Established);
        (w, iss)
    }

    /// A server socket up to the peer's SYN and our SYN|ACK, sent at `t` ms. Returns our ISN.
    fn synack_sent(w: &mut W, t: i64) -> i32 {
        w.s.listen(LP).unwrap();
        w.feed(t, seg(TcpControl::Syn, PEER_ISN, None, 1000, &[]));
        let synack = w.poll(t).expect("SYN|ACK");
        assert_eq!(synack.control, TcpControl::Syn);
        synack.seq.0
    }

    fn panic_text(r: &std::thread::Result<()>) -> String {
        match r {
            Ok(()) => "no panic".into(),
            Err(e) => e.downcast_ref::<&str>().map(|s| s.to_string()).or_else(|| e.downcast_ref::<String>().cloned()).unwrap_or_default(),
        }
    }

    /// The first RTT sample is the SYN|ACK's. The handshake ACK is processed 20 days later.
    #[test]
    fn late_handshake_ack_overflows_rtt_estimator() {
        let mut w = W::new(64, 64);
        let iss = synack_sent(&mut w, 0);
        let r = catch_unwind(AssertUnwindSafe(|| {
            w.feed(20 * 24 * 3600 * 1000, seg(TcpControl::None, PEER_ISN + 1, Some(iss + 1), 1000, &[]));
        }));
        println!("observed (ACK 20 days late, debug_assertions = {}): {}; srtt = {} ms, rto = {} ms",
            cfg!(debug_assertions), panic_text(&r), w.s.rtte.srtt, w.s.rtte.rto);
        if cfg!(debug_assertions) { assert!(r.is_err()); } else { assert_eq!(w.s.rtte.rto, RTTE_MAX_RTO); }
    }

    /// The same by a clock step. `Instant::now()` is `SystemTime::now()`. The SYN|ACK goes out 10 s
    /// after a boot at the epoch (no real-time clock); the clock is then set to 2026-10-31T00:00Z and
    /// the handshake ACK is processed. The sample is the difference in ms truncated to `u32`.
    #[test]
    fn wall_clock_step_overflows_rtt_estimator() {
        let mut w = W::new(64, 64);
        let iss = synack_sent(&mut w, 10_000);
        let r = catch_unwind(AssertUnwindSafe(|| {
            w.feed(1_793_404_800_000, seg(TcpControl::None, PEER_ISN + 1, Some(iss + 1), 1000, &[]));
        }));
        println!("observed (clock set from 1970 to 2026-10-31, debug_assertions = {}): {}; srtt = {} ms, rto = {} ms",
            cfg!(debug_assertions), panic_text(&r), w.s.rtte.srtt, w.s.rtte.rto);
        if cfg!(debug_assertions) { assert!(r.is_err()); } else { assert_eq!(w.s.rtte.rto, RTTE_MAX_RTO); }
    }

    /// A backward step. Data is sent at 1000 s and the clock is then set back by 1000 s. The
    /// retransmission due 1 s after the send goes out only when the clock reaches 1001 s again.
    #[test]
    fn clock_set_back_delays_retransmission() {
        let (mut w, _iss) = established(256, 64, 1000);
        w.s.send_slice(&[7u8; 100]).unwrap();
        let first = w.poll(1_000_000).expect("the data goes out at 1000 s");
        assert_eq!(first.payload.len(), 100);
        // the clock is set back by 1000 s; real time goes on: 2 s, 500 s and 1000.5 s after the send
        let at_2 = w.poll(2_000).map(|o| o.payload.len());
        let wake = w.s.poll_at(&mut w.cx);
        let at_500 = w.poll(500_000).map(|o| o.payload.len());
        let at_1000 = w.poll(1_000_500).map(|o| o.payload.len());
        let at_1001 = w.poll(1_001_100).map(|o| o.payload.len());
        println!("observed: sent at 1000 s, clock set back by 1000 s; poll_at = {:?}; retransmission at clock 2 s: {:?}, 500 s: {:?}, 1000.5 s: {:?}, 1001.1 s: {:?}",
            wake, at_2, at_500, at_1000, at_1001);
        assert_eq!((at_2, at_500, at_1000), (None, None, None));
        assert_eq!(at_1001, Some(100));
    }
}
