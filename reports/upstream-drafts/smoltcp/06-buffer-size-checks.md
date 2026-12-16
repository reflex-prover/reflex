# tcp: `Socket::new` does not bound the transmit buffer (panic above 2 GiB) and lets a 1 GiB receive buffer advertise window scale 15

`Socket::new` checks only the receive buffer's capacity, and that check is off by one. Two consequences,
both for buffer sizes far beyond ordinary use:

1. **Transmit buffer above 2 GiB.** Any transmit buffer is accepted. Once more than `i32::MAX` octets are
   queued, the next ACK makes `process` compute `self.local_seq_no + unacknowledged`, and
   `TcpSeqNumber + usize` panics for an operand above `i32::MAX`. The panic is explicit, so it occurs in
   release builds too.
2. **Receive buffer of exactly 1 GiB.** The check is `rx_capacity > (1 << 30)`, so 2^30 octets pass. For
   that capacity `rx_cap_log2` is 31 and the window shift is 15. The SYN and SYN|ACK then carry window
   scale 15, above the limit of 14 that the comment over the check quotes. A peer that follows RFC 7323
   §2.3 uses 14 instead (smoltcp's own parser does, `src/wire/tcp.rs` line 955) and reads every advertised
   window at half its value.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying
smoltcp's TCP socket against a model of RFC 9293 with [Verus](https://github.com/verus-lang/verus). The
verifier could not prove that the sequence-number additions in `process` stay in range, or that the
advertised shift is at most 14, without assuming bounds on the two buffers that `Socket::new` does not
enforce. The tests below confirm the behaviour on main.
**LLM disclosure:** LLM tools helped us write the proof annotations, the tests and this text. The finding
itself comes from the verifier.

**Where.** `src/socket/tcp.rs`, `Socket::new` (lines 609–618 and 639 on main 7de3776; the same in
v0.14.0), and `reset` (line 1009), which recomputes the shift the same way:

```rust
// From RFC 1323:
// [...] the above constraints imply that 2 * the max window size must be less
// than 2**31 [...] Thus, the shift count must be limited to 14 (which allows
// windows of 2**30 = 1 Gbyte).
#[cfg(not(target_pointer_width = "16"))] // Prevent overflow
if rx_capacity > (1 << 30) {
    panic!("receiving buffer too large, cannot exceed 1 GiB")
}
let rx_cap_log2 = mem::size_of::<usize>() * 8 - rx_capacity.leading_zeros() as usize;
// ...
remote_win_shift: rx_cap_log2.saturating_sub(16) as u8,
```

The panic of case 1 is in `src/wire/tcp.rs`, `impl ops::Add<usize> for SeqNumber` (line 44).

**Reproduction.** Case 1: a server socket with a transmit buffer of 2^31 + 4096 octets reaches
ESTABLISHED, the application fills the buffer through `send`, and the peer sends a plain ACK. Case 2: a
listening socket with a receive buffer of 2^30 octets answers a SYN that carries a window-scale option.
On main 7de3776 (release build shown; the debug build prints the same with `debug_assertions = true`),
the second line's panic is raised at `src/wire/tcp.rs:44:13`:

```
observed: receive buffer 2^30 octets; the SYN|ACK's window scale = Some(15) (RFC 7323: at most 14)
observed: 2147487744 octets queued (i32::MAX = 2147483647); the next ACK: attempt to add to sequence number with unsigned overflow (debug_assertions = false)
```

To run it, append the module to `src/socket/tcp.rs` and run
`cargo test --lib repro -- --nocapture --test-threads=1`. The tests pass on main, because they assert the
faulty behaviour. They allocate 2 GiB and 1 GiB.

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
```

</details>

**Impact.** Low. Both cases need the application to configure a socket buffer of 1 GiB or more; no peer
can cause either one. Case 1 is a panic in release builds once the buffer holds more than 2 GiB. Case 2
costs throughput only: the peer sees half the window, so it never overruns the buffer.

**Fix.** The patch below bounds the transmit buffer in `Socket::new` as the receive buffer is bounded, and
caps the shift at 14 in `Socket::new` and `reset`. With it, all 685 library tests pass on main 7de3776;
the 1 GiB receive buffer advertises scale 14, and `Socket::new` rejects the oversized transmit buffer.
We have not verified this patch formally. Rejecting `rx_capacity >= (1 << 30)` would be an alternative for
case 2, but it changes which sizes `Socket::new` accepts.

<details><summary>Patch against main 7de3776</summary>

```diff
diff --git a/src/socket/tcp.rs b/src/socket/tcp.rs
index 2b86f74..fd7a010 100644
--- a/src/socket/tcp.rs
+++ b/src/socket/tcp.rs
@@ -615,6 +615,12 @@ impl<'a> Socket<'a> {
         if rx_capacity > (1 << 30) {
             panic!("receiving buffer too large, cannot exceed 1 GiB")
         }
+        // Sequence numbers are compared and advanced in `i32`, so the octets queued for
+        // transmission must stay well below 2**31.
+        #[cfg(not(target_pointer_width = "16"))] // Prevent overflow
+        if tx_buffer.capacity() > (1 << 30) {
+            panic!("transmit buffer too large, cannot exceed 1 GiB")
+        }
         let rx_cap_log2 = mem::size_of::<usize>() * 8 - rx_capacity.leading_zeros() as usize;
 
         Socket {
@@ -636,7 +642,8 @@ impl<'a> Socket<'a> {
             remote_last_ack: None,
             remote_last_win: 0,
             remote_win_len: 0,
-            remote_win_shift: rx_cap_log2.saturating_sub(16) as u8,
+            // A buffer of exactly 2**30 octets would give 15; RFC 7323 limits the shift to 14.
+            remote_win_shift: rx_cap_log2.saturating_sub(16).min(14) as u8,
             remote_win_scale: None,
             remote_has_sack: false,
             remote_mss: DEFAULT_MSS,
@@ -1006,7 +1013,7 @@ impl<'a> Socket<'a> {
         self.remote_last_win = 0;
         self.remote_win_len = 0;
         self.remote_win_scale = None;
-        self.remote_win_shift = rx_cap_log2.saturating_sub(16) as u8;
+        self.remote_win_shift = rx_cap_log2.saturating_sub(16).min(14) as u8;
         self.remote_mss = DEFAULT_MSS;
         self.remote_last_ts = None;
         self.ack_delay_timer = AckDelayTimer::Idle;
```

</details>
