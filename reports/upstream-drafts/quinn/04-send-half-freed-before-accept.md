# proto: freeing the send half of a peer's stream before `accept` underflows `send_streams`

`send_streams` is incremented when the application opens a stream (`Streams::open`) or accepts a peer's
bidirectional stream (`Streams::accept`). It is decremented whenever a send half is freed (`stream_freed`). A send
half can be freed before the stream is accepted: `Connection::send_stream(id)` hands out a `SendStream` for any
bidirectional stream the peer has opened, `finish` and `reset` work on it, and the acknowledgement of the FIN or of
the RESET_STREAM frees it. The count is then decremented without having been incremented. A build with overflow
checks panics while processing the acknowledgement. A release build wraps the count to `usize::MAX`.

This needs an application that drives quinn-proto directly. The `quinn` crate creates a `SendStream` only in
`open_bi`, `open_uni` and `accept_bi`, so its users cannot reach it.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying quinn-proto's
stream layer (`connection/streams` and the assembler) with [Verus](https://github.com/verus-lang/verus), against a
model of RFC 9000's stream states and flow control (§2–4). For `stream_freed`, the verifier could not prove that
`self.send_streams -= 1` does not underflow: nothing ties a freed send half to an earlier increment. The tests below
reproduce it on main.

**Verified version.** The verified port of quinn-proto and its proof are public in [ReFlex](https://github.com/reflex-prover/reflex): [`src/ports/quinn`](https://github.com/reflex-prover/reflex/tree/main/src/ports/quinn), with a [summary of what is proved and what is trusted](https://github.com/reflex-prover/reflex/blob/main/docs/ghost-log/quinn/verification-summary.md). The method is described in [the paper](https://arxiv.org/abs/2612.17672).

**LLM disclosure:** LLM tools helped us write the proof annotations, the tests and this text. The finding itself
comes from the verifier.

**Where.** The code below is from `main` c3adb769 (2026-12-15). The same lines are on the `0.11.x` branch and in
quinn-proto 0.11.19.

`quinn-proto/src/connection/streams/state.rs`, `stream_freed` (line 1024):

```rust
if half == StreamHalf::Send {
    self.send_streams -= 1;
}
```

`quinn-proto/src/connection/streams/mod.rs`, `accept` (line 63), one of the two increments:

```rust
let x = self.state.next_reported_remote[dir as usize];
self.state.next_reported_remote[dir as usize] = x + 1;
if dir == Dir::Bi {
    self.state.send_streams += 1;
}
```

`quinn-proto/src/connection/mod.rs`, `send_stream` (line 449), checks the direction and the initiator, but not
whether the stream has been accepted:

```rust
pub fn send_stream(&mut self, id: StreamId) -> SendStream<'_> {
    assert!(id.dir() == Dir::Bi || id.initiator() == self.side.side());
```

**Reproduction.** Two tests, on a server whose peer opens bidirectional stream 0.

1. `finish_before_accept`. The peer sends a STREAM frame. The application does not call `accept`, and finishes the
   stream's send half. The FIN is written and acknowledged.
2. `reset_on_stopped_before_accept`. The peer's first frame on the stream is STOP_SENDING. quinn-proto reports
   `StreamEvent::Stopped { id }`, so the application learns the id from an event, without `accept`. It answers with
   `reset`, as it would for any stopped stream. The RESET_STREAM is acknowledged.

Output on main, debug build (`--test-threads=1`; the lines the test prints and the two panics in `stream_freed`):

```
observed: stream opened by the peer, not accepted: send_streams = 0
observed: finish(): Ok(())
thread 'connection::streams::state::tests::finish_before_accept' (4125956) panicked at quinn-proto/src/connection/streams/state.rs:1025:13:
attempt to subtract with overflow
observed: acknowledgement of the FIN: panicked
observed: event Opened { dir: Bi }
observed: event Stopped { id: StreamId(0), error_code: 0 }
observed: reset(): Ok(()); send_streams = 0
thread 'connection::streams::state::tests::reset_on_stopped_before_accept' (4125976) panicked at quinn-proto/src/connection/streams/state.rs:1025:13:
attempt to subtract with overflow
observed: acknowledgement of the RESET_STREAM: panicked
```

Output on main, `--release`:

```
observed: stream opened by the peer, not accepted: send_streams = 0
observed: finish(): Ok(())
observed: acknowledgement of the FIN: send_streams = 18446744073709551615
observed: event Opened { dir: Bi }
observed: event Stopped { id: StreamId(0), error_code: 0 }
observed: reset(): Ok(()); send_streams = 0
observed: acknowledgement of the RESET_STREAM: send_streams = 18446744073709551615
```

To run the tests:
1. Paste the functions into `mod tests` at the end of `quinn-proto/src/connection/streams/state.rs`. They use that
   module's `make` helper.
2. Run `cargo test -p quinn-proto --lib before_accept -- --nocapture --test-threads=1`, and again with `--release`.

Both fail on main and pass with the patch below.

<details><summary>Tests (in <code>state.rs</code>'s <code>mod tests</code>)</summary>

```rust
// The peer opens bidirectional stream 0. Before `Streams::accept` has returned it, the application finishes its
// send half through `SendStream` (`Connection::send_stream(id)` takes any id). When the FIN is acknowledged the
// send half is freed and `send_streams` is decremented, although only `open` and `accept` increment it. Fails on
// main: a panic with overflow checks; without them (`--release`) the count wraps to `usize::MAX`.
#[test]
fn finish_before_accept() {
    let mut server = make(Side::Server);
    let (mut pending, state) = (Retransmits::default(), ConnState::Established);
    let id = StreamId::new(Side::Client, Dir::Bi, 0);
    let _ = server
        .received(frame::Stream { id, offset: 0, fin: false, data: Bytes::from_static(&[1; 4]) }, 4)
        .unwrap();
    println!("observed: stream opened by the peer, not accepted: send_streams = {}", server.send_streams);
    let r = SendStream { id, state: &mut server, pending: &mut pending, conn_state: &state }.finish();
    println!("observed: finish(): {:?}", r);
    let mut buf = Vec::new();
    let metas = server.write_stream_frames(&mut buf, 1000, true);
    let out = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        for meta in metas {
            server.received_ack_of(meta);
        }
    }));
    if out.is_err() {
        println!("observed: acknowledgement of the FIN: panicked");
        panic!("acknowledging the FIN panicked");
    }
    println!("observed: acknowledgement of the FIN: send_streams = {}", server.send_streams);
    assert_eq!(server.send_streams, 0, "send_streams wrapped");
    // Accepting the stream afterwards must not count a send half that is already gone
    let accepted = Streams { state: &mut server, conn_state: &state }.accept(Dir::Bi);
    println!("observed: accept(): {:?}; send_streams = {}", accepted, server.send_streams);
    assert_eq!(accepted, Some(id));
    assert_eq!(server.send_streams, 0, "a freed send half was counted");
}

// The same through an event. The peer's first frame on bidirectional stream 0 is STOP_SENDING, so the application
// sees `StreamEvent::Stopped { id }` for a stream it has not accepted. It answers with `reset`, as it would for
// any stopped stream. Fails on main when the RESET_STREAM is acknowledged.
#[test]
fn reset_on_stopped_before_accept() {
    let mut server = make(Side::Server);
    let (mut pending, state) = (Retransmits::default(), ConnState::Established);
    let id = StreamId::new(Side::Client, Dir::Bi, 0);
    server.received_stop_sending(id, 0u32.into());
    let mut stopped = None;
    while let Some(event) = server.poll() {
        println!("observed: event {:?}", event);
        if let StreamEvent::Stopped { id, error_code } = event {
            stopped = Some((id, error_code));
        }
    }
    let (id, code) = stopped.expect("a Stopped event");
    let r = SendStream { id, state: &mut server, pending: &mut pending, conn_state: &state }.reset(code);
    println!("observed: reset(): {:?}; send_streams = {}", r, server.send_streams);
    let out = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| server.reset_acked(id)));
    if out.is_err() {
        println!("observed: acknowledgement of the RESET_STREAM: panicked");
        panic!("acknowledging the RESET_STREAM panicked");
    }
    println!("observed: acknowledgement of the RESET_STREAM: send_streams = {}", server.send_streams);
    assert_eq!(server.send_streams, 0, "send_streams wrapped");
}
```

</details>

**Impact.** Low.
- Only an application that uses quinn-proto directly is exposed, and only if it finishes or resets the send half of
  a peer's bidirectional stream before `accept` has returned that stream. Handling `StreamEvent::Stopped` before
  draining `accept` is one way to get there; the peer chooses when to send STOP_SENDING and the acknowledgement.
- With overflow checks, processing the acknowledgement panics.
- Without them, `Streams::send_streams()` reports `usize::MAX`. `Connection::close`'s documentation tells
  applications that a count of 0 means all outstanding stream data has been delivered. If the application accepts
  the stream later, the increment wraps the count back (by reading); if it never does, the count stays wrong.
- With the underflow alone fixed, a later `accept` would still count a send half that no longer exists, and the
  count would never return to 0. The patch covers both.

**Fix.** Keep the count to what its two increments cover: streams opened locally and streams accepted.
`stream_freed` decrements only for those, and `accept` does not count a send half that is already gone. An
alternative is to make `SendStream`'s methods return `ClosedStream` for a stream that has not been accepted; that
changes what the API allows, so we did not choose it here.

The patch is not part of our verified port, where this case is excluded by a precondition on `SendStream`. It passes
quinn-proto's whole suite on main c3adb769, 374 unit tests and 3 doc tests, and the two tests above in debug and in
release builds: `send_streams` stays 0, also after a later `accept`.

<details><summary>Patch against main c3adb769</summary>

```diff
diff --git a/quinn-proto/src/connection/streams/mod.rs b/quinn-proto/src/connection/streams/mod.rs
index c12f1465..019f8f44 100644
--- a/quinn-proto/src/connection/streams/mod.rs
+++ b/quinn-proto/src/connection/streams/mod.rs
@@ -67,11 +67,14 @@ impl<'a> Streams<'a> {
 
         let x = self.state.next_reported_remote[dir as usize];
         self.state.next_reported_remote[dir as usize] = x + 1;
-        if dir == Dir::Bi {
+        let id = StreamId::new(!self.state.side, dir, x);
+        // Count the send half unless it was already freed: it can be finished or reset, and
+        // acknowledged, before the stream is accepted
+        if dir == Dir::Bi && self.state.send.contains_key(&id) {
             self.state.send_streams += 1;
         }
 
-        Some(StreamId::new(!self.state.side, dir, x))
+        Some(id)
     }
 
     #[cfg(fuzzing)]
diff --git a/quinn-proto/src/connection/streams/state.rs b/quinn-proto/src/connection/streams/state.rs
index a1150a55..aadcdbfd 100644
--- a/quinn-proto/src/connection/streams/state.rs
+++ b/quinn-proto/src/connection/streams/state.rs
@@ -1021,7 +1021,12 @@ impl StreamsState {
                 self.ensure_remote_streams(id.dir());
             }
         }
-        if half == StreamHalf::Send {
+        // `send_streams` counts the send halves of streams that were opened locally or accepted. The
+        // send half of a peer's stream can be freed before the application accepts the stream
+        if half == StreamHalf::Send
+            && (id.initiator() == self.side
+                || id.index() < self.next_reported_remote[id.dir() as usize])
+        {
             self.send_streams -= 1;
         }
     }
```

</details>
