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

    fn panic_text(r: &std::thread::Result<()>) -> String {
        match r {
            Ok(()) => "no panic".into(),
            Err(e) => e.downcast_ref::<&str>().map(|s| s.to_string()).or_else(|| e.downcast_ref::<String>().cloned()).unwrap_or_default(),
        }
    }

    /// A transmit buffer above 2 GiB is accepted. Once more than i32::MAX octets are queued, the next
    /// ACK panics in the sequence-number arithmetic. The closure API queues the octets without writing
    /// them. (Allocates 2 GiB.)
    #[test]
    fn tx_buffer_over_2gib_panics_on_ack() {
        let (mut w, iss) = established((1usize << 31) + 4096, 64, 65535);
        let queued = w.s.send(|buf| (buf.len(), buf.len())).unwrap_or(0);
        let r = catch_unwind(AssertUnwindSafe(|| {
            w.feed(10, seg(TcpControl::None, PEER_ISN + 1, Some(iss + 1), 65535, &[]));
        }));
        println!("observed: {} octets queued (i32::MAX = {}); the next ACK: {} (debug_assertions = {})",
            queued, i32::MAX, panic_text(&r), cfg!(debug_assertions));
        assert!(queued > i32::MAX as usize && r.is_err());
    }

    /// A receive buffer of exactly 1 GiB passes `Socket::new` (only `> 1 << 30` panics) and makes the
    /// socket advertise a window scale of 15. (Allocates 1 GiB.)
    #[test]
    fn rx_buffer_of_1gib_advertises_window_scale_15() {
        let mut w = W::new(64, 1 << 30);
        w.s.listen(LP).unwrap();
        let mut syn = seg(TcpControl::Syn, PEER_ISN, None, 1000, &[]);
        syn.window_scale = Some(0);
        w.feed(0, syn);
        w.at(0);
        let mut ws = None;
        let _: Result<(), ()> = w.s.dispatch(&mut w.cx, |_, _, (_, t)| {
            ws = Some(t.window_scale);
            Ok(())
        });
        println!("observed: receive buffer 2^30 octets; the SYN|ACK's window scale = {:?} (RFC 7323: at most 14)", ws.flatten());
        assert_eq!(ws, Some(Some(15)));
    }
}
