# tcp: an RTT sample of more than about 16 days overflows `RttEstimator::sample`; a step of the `Instant::now()` clock produces one

`RttEstimator::on_ack` takes an RTT sample as the difference of two clock readings in milliseconds, cast
to `u32`, with no upper bound. `RttEstimator::sample` then computes `rttvar * RTTE_K`, `srtt + margin`,
`rttvar * 3 + diff` and `srtt * 7 + new_rtt` in `u32`. A first sample above about 1.43e9 ms (16.6 days)
overflows `srtt + margin`; larger ones overflow the multiplication. A debug build panics. A release build
wraps, keeps the bogus sample as `srtt`, and sets the RTO to its 60 s maximum.

No network delay is that long. The sample gets that large when the clock passed to `Interface::poll`
jumps forward between a segment and its ACK. `Instant::now()` (feature `std`), which the examples use,
reads `std::time::SystemTime`, so setting the system clock is such a jump. One example is a host
without a real-time clock that starts at the epoch and is set by NTP while a connection is being opened.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying
smoltcp's TCP socket against a model of RFC 9293 with [Verus](https://github.com/verus-lang/verus). The
verifier could not prove that the arithmetic in `RttEstimator::sample` does not overflow without a bound
on the sample, and nothing in the code provides one. We then checked by hand what the clock may do, which
led to `Instant::now()`. The tests below confirm the behaviour on main.
**LLM disclosure:** LLM tools helped us write the proof annotations, the tests and this text. The finding
itself comes from the verifier.

**Where.** `src/socket/tcp.rs`, `RttEstimator::on_ack` (line 273 on main 7de3776; the same in v0.14.0) and
`RttEstimator::sample` (lines 227–242):

```rust
self.sample((timestamp - sent_timestamp).total_millis() as u32);
```

```rust
let diff = (self.srtt as i32 - new_rtt as i32).unsigned_abs();
self.rttvar = (self.rttvar * 3 + diff).div_ceil(4);
self.srtt = (self.srtt * 7 + new_rtt).div_ceil(8);
// ...
let margin = RTTE_MIN_MARGIN.max(self.rttvar * RTTE_K);
self.rto = (self.srtt + margin).clamp(self.min_rto as u32, RTTE_MAX_RTO as u32) as u16;
```

The clock: `src/time.rs`, `Instant::now` (lines 64–73), documented as "Create a new `Instant` from the
current `std::time::SystemTime`". The type's own documentation describes an `Instant` as "a number of
microseconds, monotonically increasing since an arbitrary moment in time, such as system startup".

**Reproduction.** A listening socket receives a SYN and sends its SYN|ACK, which starts an RTT
measurement. The ACK that completes the handshake is processed with a much later clock reading: 20 days
later in the first test; in the second, the SYN|ACK is sent at 10 s and the ACK is processed at
2026-10-31T00:00Z. On main 7de3776, debug build (the panics are raised at `src/socket/tcp.rs:242:20` and `241:42`):

```
observed (ACK 20 days late, debug_assertions = true): attempt to add with overflow; srtt = 1728000000 ms, rto = 1000 ms
observed (clock set from 1970 to 2026-10-31, debug_assertions = true): attempt to multiply with overflow; srtt = 2403427568 ms, rto = 1000 ms
```

Release build:

```
observed (ACK 20 days late, debug_assertions = false): no panic; srtt = 1728000000 ms, rto = 60000 ms
observed (clock set from 1970 to 2026-10-31, debug_assertions = false): no panic; srtt = 2403427568 ms, rto = 60000 ms
```

The third test shows the backward direction, which involves no overflow. Data is sent at clock 1000 s and
the clock is then set back by 1000 s. The retransmission due one second after the send goes out only when
the clock is past 1001 s again, and `poll_at` asks the caller to wait until then (both builds):

```
observed: sent at 1000 s, clock set back by 1000 s; poll_at = Time(Instant { micros: 1001000000 }); retransmission at clock 2 s: None, 500 s: None, 1000.5 s: None, 1001.1 s: Some(100)
```

To run it, append the module to `src/socket/tcp.rs` and run
`cargo test --lib repro -- --nocapture --test-threads=1` (add `--release` for the release build). The
tests pass on main, because they assert the faulty behaviour.

<details><summary>Test module</summary>

```rust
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
```

</details>

**Impact.** Low. No peer can cause it: it needs the local clock to jump by weeks or more between a
segment and its ACK, which in practice means an application that passes wall-clock time
(`Instant::now()`) on a host whose clock gets set. A debug build then panics. A release build does not
panic; the socket's RTO is 60 s, so a lost segment is retransmitted late until further samples bring the
estimate down. An application that passes a monotonic clock, as embedded users normally do, is not
affected.

**Fix.** The patch below bounds the sample at `RTTE_MAX_RTO` (60 s) before the cast. A longer sample cannot
raise the RTO further, and with samples of at most 60,000 ms the arithmetic in `sample` stays far inside
`u32`. With the patch, all 685 library tests pass on main 7de3776, and the first two tests above report no
panic and `srtt = 60000 ms, rto = 60000 ms` in both builds: the overflow is gone, while one bad sample
still gives the maximum RTO. We have not verified this patch formally.

The patch does not change the clock. Whether `Instant::now()` should read a monotonic clock is a separate
question that we leave to you: `Instant::from(std::time::Instant::now())` already gives one, and the
backward case above goes away with it.

<details><summary>Patch against main 7de3776</summary>

```diff
diff --git a/src/socket/tcp.rs b/src/socket/tcp.rs
index 2b86f74..642000e 100644
--- a/src/socket/tcp.rs
+++ b/src/socket/tcp.rs
@@ -270,7 +270,12 @@ impl RttEstimator {
         if let Some((sent_timestamp, sent_seq)) = self.timestamp
             && seq >= sent_seq
         {
-            self.sample((timestamp - sent_timestamp).total_millis() as u32);
+            // An RTO is at most RTTE_MAX_RTO, so a longer sample carries no more information;
+            // bounding it also keeps the arithmetic in `sample` within `u32`.
+            let rtt = (timestamp - sent_timestamp)
+                .total_millis()
+                .min(RTTE_MAX_RTO as u64);
+            self.sample(rtt as u32);
             self.timestamp = None;
         }
     }
```

</details>
