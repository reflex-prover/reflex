# proto: shrinking and then growing the receive window raises MAX_DATA with nothing read

`set_receive_window` cannot take back credit already granted, so it records a shrink as a debt
(`receive_window_shrink_debt`). Read credits pay that debt before they raise `local_max_data`. Growing the window,
however, adds the whole growth to `local_max_data` and leaves the debt in place. Shrinking by `d` and growing back by
`d` therefore returns the window to its old size but raises the credit by `d`, with nothing read. Each further round
adds another `d`. `Connection::set_receive_window` queues a MAX_DATA whenever the window grows, so the peer can make
the receiver buffer unread data beyond every receive window the application has configured.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying quinn-proto's
stream layer (`connection/streams` and the assembler) with [Verus](https://github.com/verus-lang/verus), against a
model of RFC 9000's stream states and flow control (§2–4). Its flow-control property is that the credit granted never
exceeds the largest receive window configured plus the data consumed. For `StreamsState::set_receive_window`, the
verifier could not prove this property. It failed only in the growing branch, and only while a shrink debt is
outstanding. The test below reproduces the failure on main.

**Verified version.** The verified port of quinn-proto and its proof are public in [ReFlex](https://github.com/reflex-prover/reflex): [`src/ports/quinn`](https://github.com/reflex-prover/reflex/tree/main/src/ports/quinn), with a [summary of what is proved and what is trusted](https://github.com/reflex-prover/reflex/blob/main/docs/ghost-log/quinn/verification-summary.md). The method is described in [the paper](https://arxiv.org/abs/2612.17672).

**LLM disclosure:** LLM tools helped us write the proof annotations, the test and this text. The finding itself
comes from the verifier.

**Where.** `quinn-proto/src/connection/streams/state.rs` on `main` c3adb769 (2026-12-15). The code is the same in
quinn-proto 0.11.19.

`set_receive_window`:

```rust
if receive_window > self.receive_window {
    self.local_max_data = self
        .local_max_data
        .saturating_add(receive_window - self.receive_window);
    expanded = true;
} else {
    let diff = self.receive_window - receive_window;
    self.receive_window_shrink_debt = self.receive_window_shrink_debt.saturating_add(diff);
}
self.receive_window = receive_window;
```

`add_read_credits`, which pays the debt first:

```rust
if credits > self.receive_window_shrink_debt {
    let net_credits = credits - self.receive_window_shrink_debt;
    self.local_max_data = self.local_max_data.saturating_add(net_credits);
    self.receive_window_shrink_debt = 0;
} else {
    self.receive_window_shrink_debt -= credits;
}
```

**Reproduction.** The connection receive window is 1 MiB. The test runs ten rounds of shrinking the window by half
and growing it back, with nothing read. The window ends at 1 MiB, and MAX_DATA at 6 MiB. The peer then sends 6 MiB
over six streams, each within its stream window. All of it is accepted and buffered unread:

```
observed: window 1048576 after 10 rounds of -524288 / +524288, nothing read: MAX_DATA advertised 6291456
observed: peer sent 6291456 bytes on 6 streams, all accepted and unread
```

To run the test:
1. Paste the function into `mod tests` at the end of `quinn-proto/src/connection/streams/state.rs`. It uses that
   module's `make` helper.
2. Run `cargo test -p quinn-proto --lib shrink_then_grow -- --nocapture`.

It fails on main and passes with the patch below. quinn's existing tests cover shrinking and growing separately, not
one after the other.

<details><summary>Test (in <code>state.rs</code>'s <code>mod tests</code>)</summary>

```rust
// Shrinking the receive window records a debt that read credits pay before they raise `local_max_data`; growing
// the window adds the whole growth to `local_max_data` without paying the debt. Ten rounds of "shrink by half, grow
// back", with nothing read, leave the window at 1 MiB and MAX_DATA at 6 MiB. Fails on main: the peer then sends
// 6 MiB over several streams, and all of it is accepted and buffered unread.
#[test]
fn shrink_then_grow_receive_window() {
    let mut client = make(Side::Client);
    let window = client.receive_window;
    let d = window / 2;
    for _ in 0..10 {
        client.set_receive_window(VarInt::from_u64(window - d).unwrap());
        client.set_receive_window(VarInt::from_u64(window).unwrap());
    }
    let mut pending = Retransmits::default();
    pending.max_data = true;
    let mut buf = Vec::new();
    client.write_control_frames(&mut buf, &mut pending, &mut ThinRetransmits::default(), &mut FrameStats::default(), 1200);
    let advertised = u64::from(client.sent_max_data);
    println!(
        "observed: window {} after 10 rounds of -{} / +{}, nothing read: MAX_DATA advertised {}",
        client.receive_window, d, d, advertised
    );
    let mut left = advertised;
    let mut i = 0;
    while left > 0 {
        let n = left.min(client.stream_receive_window);
        let id = StreamId::new(Side::Server, Dir::Uni, i);
        let _ = client
            .received(frame::Stream { id, offset: 0, fin: false, data: Bytes::from(vec![0u8; n as usize]) }, n as usize)
            .unwrap();
        left -= n;
        i += 1;
    }
    println!("observed: peer sent {} bytes on {} streams, all accepted and unread", client.data_recvd, i);
    assert!(advertised <= window, "MAX_DATA passed the configured window with nothing read");
}
```

</details>

**Impact.** The receive window is the application's bound on how much unread data one connection may buffer. An
application that changes the window at runtime, for example shrinking it under memory pressure and restoring it
later, loses that bound. Each cycle adds the amount shrunk. The peer needs nothing special: it only sends up to the
MAX_DATA it was given.

**Fix.** In the growing branch, let the growth pay any outstanding debt first, as read credits do, and add only the
rest to `local_max_data`. The return value is unchanged.

**Formally verified fix.** We made this change in our Verus port. Verus now proves that `local_max_data`, and so
every MAX_DATA sent, never exceeds the largest receive window configured plus the data consumed, across any sequence
of window changes, reads, resets and stops. The upstream patch passes quinn-proto's whole suite, 374 unit tests and 3
doc tests. It also fixes the failure shown above: MAX_DATA stays at 1 MiB after the ten rounds.

<details><summary>Patch against main c3adb769</summary>

```diff
diff --git a/quinn-proto/src/connection/streams/state.rs b/quinn-proto/src/connection/streams/state.rs
index 4795a9cb..9f520297 100644
--- a/quinn-proto/src/connection/streams/state.rs
+++ b/quinn-proto/src/connection/streams/state.rs
@@ -929,9 +929,17 @@ impl StreamsState {
         let receive_window = receive_window.into();
         let mut expanded = false;
         if receive_window > self.receive_window {
-            self.local_max_data = self
-                .local_max_data
-                .saturating_add(receive_window - self.receive_window);
+            // Growth pays an outstanding shrink debt first, as read credits do; otherwise shrinking and then growing
+            // the window raises the flow control limit without any data being read
+            let grow = receive_window - self.receive_window;
+            if grow > self.receive_window_shrink_debt {
+                self.local_max_data = self
+                    .local_max_data
+                    .saturating_add(grow - self.receive_window_shrink_debt);
+                self.receive_window_shrink_debt = 0;
+            } else {
+                self.receive_window_shrink_debt -= grow;
+            }
             expanded = true;
         } else {
             let diff = self.receive_window - receive_window;
```

</details>
