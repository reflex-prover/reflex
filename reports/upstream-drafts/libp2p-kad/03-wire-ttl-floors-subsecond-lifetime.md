# kad: the wire TTL floors a record's remaining lifetime, so a record with less than a second left is sent as one that never expires

### Summary

`record_to_proto` writes a record's remaining lifetime as `(t - now).as_secs() as u32`. With less than a
second left the whole seconds are 0, and `record_from_proto` reads a `ttl` of 0 as "does not expire". The
receiver of such a PUT_VALUE then gives the record its own record TTL, 48 h by default, instead of the
fraction of a second the sender had left. A second, minor edge case is described under Impact: above
`u32::MAX` seconds (about 136 years) the `as u32` cast wraps instead of saturating.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying
rust-libp2p's Kademlia behaviour against a model of the libp2p Kademlia DHT specification and the Kademlia paper
with [Verus](https://github.com/verus-lang/verus), and the verifier could not prove, for this code path, that a
record whose deadline is still ahead when it is encoded is sent with a lifetime. The tests below reproduce the
behaviour on master.

**Verified version.** The verified port of libp2p-kad and its proof are public in [ReFlex](https://github.com/reflex-prover/reflex): [`src/ports/kad`](https://github.com/reflex-prover/reflex/tree/main/src/ports/kad), with a [summary of what is proved and what is trusted](https://github.com/reflex-prover/reflex/blob/main/docs/ghost-log/libp2p/verification-summary.md) and [the record of the verified fixes](https://github.com/reflex-prover/reflex/blob/main/docs/ghost-log/libp2p/fixes.md). The method is described in [the paper](https://arxiv.org/abs/2612.17672).

**LLM disclosure:** LLM tools helped us write the proof annotations, the tests and this text. The finding comes
from the verification.

**Where.** `protocols/kad/src/protocol.rs`, `record_to_proto`, lines 596–606 on master 7105dc9 (the same in
libp2p-kad 0.49.0):

```rust
        ttl: record
            .expires
            .map(|t| {
                let now = Instant::now();
                if t > now {
                    (t - now).as_secs() as u32
                } else {
                    1 // because 0 means "does not expire"
                }
            })
            .unwrap_or(0),
```

`record_from_proto`, lines 577–581, gives 0 that meaning:

```rust
    let expires = if record.ttl > 0 {
        Some(Instant::now() + Duration::from_secs(record.ttl as u64))
    } else {
        None
    };
```

The field is rust-libp2p's own extension of the `Record` message. `generated/dht.proto`, lines 26–28, describes
it as "The remaining TTL of the record, in seconds. Currently specific to rust-libp2p." The `Record` messages of
go-libp2p-record and js-libp2p's kad-dht have no such field, and the libp2p Kademlia DHT specification does not
cover it. The crate's own code is the only contract: 0 means "does not expire", and the encoder already avoids
writing 0 for a record past its deadline, as the comment says. It does not avoid it for the last second before
the deadline.

**Scenario.**
1. B and X are connected. B holds a record whose `expires` is 600 ms away.
2. B sends X a `PUT_VALUE` for the record (here with `put_record_to`; a replication or publication does the
   same). `record_to_proto` writes `ttl = 0`.
3. X decodes `ttl = 0` as "does not expire" and stores the record with its own record TTL: 48 h by default.

**Reproduction.** B and X are two in-memory swarms that are already connected. B calls `put_record_to` with X
as the only peer, for a record whose `expires` is `left` from now. When X reports the `PUT_VALUE` request, the
test reads how long X's stored copy has left (`store_mut().get`):

| `left` at B | X keeps the record for, master 7105dc9 | with the patch |
|---|---|---|
| 600 ms | 172800 s (48 h, X's record TTL) | 1.0 s |
| 1600 ms | 1.0 s | 2.0 s |
| 2^32 + 7 s | 6.0 s | 172800 s (48 h, X's record TTL) |

The two tests assert the correct behaviour (600 ms left must not become more than 2 s at X; more than 136
years left must not become seconds): both fail on master 7105dc9 (output below) and pass with the patch below.

To run them, append the tests to `protocols/kad/src/behaviour/test.rs` and run
`cargo test -p libp2p-kad --lib repro_ -- --nocapture`.

<details><summary>Tests</summary>

```rust
// The wire TTL floors the lifetime left, and wraps a long one. Each test asserts the correct
// behaviour, so it fails on master and passes with the fix.

use libp2p_swarm_test::SwarmExt as _;

/// B sends X a PUT_VALUE (`put_record_to`) for a record with `left` to live, over a connection
/// that is already open. Returns how long X's stored copy has to live.
async fn repro_lifetime_at_receiver(left: Duration) -> Duration {
    let behaviour = |keypair: identity::Keypair| {
        let id = keypair.public().to_peer_id();
        let mut config = Config::new(PROTOCOL_NAME);
        config
            .set_replication_interval(None)
            .set_publication_interval(None)
            .set_provider_publication_interval(None)
            .set_periodic_bootstrap_interval(None)
            .set_automatic_bootstrap_throttle(None);
        Behaviour::with_config(id, MemoryStore::new(id), config)
    };
    let mut x = Swarm::new_ephemeral_tokio(behaviour);
    let mut b = Swarm::new_ephemeral_tokio(behaviour);
    x.listen().with_memory_addr_external().await;
    b.connect(&mut x).await;
    let x_id = *x.local_peer_id();

    let key = record::Key::from(random_multihash());
    let mut record = Record::new(key.clone(), vec![4, 2]);
    record.expires = Some(Instant::now() + left);
    b.behaviour_mut()
        .put_record_to(record, std::iter::once(x_id), Quorum::One);
    let b_task = tokio::spawn(b.loop_on_next());
    loop {
        if let SwarmEvent::Behaviour(Event::InboundRequest {
            request: InboundRequest::PutRecord { .. },
        }) = x.next_swarm_event().await
        {
            break;
        }
    }
    b_task.abort();
    let now = Instant::now();
    let stored = x
        .behaviour_mut()
        .store_mut()
        .get(&key)
        .expect("X stored the record")
        .into_owned();
    stored
        .expires
        .expect("X's record TTL bounds every stored record")
        .saturating_duration_since(now)
}

/// A record with less than a second left must not outlive that second at the receiver by more
/// than the rounding. (On master it is sent with `ttl = 0`, "does not expire", and the receiver
/// gives it its own record TTL, 48 h by default.) The 1.6 s case is a control.
#[tokio::test]
async fn repro_subsecond_lifetime_stays_finite_at_the_receiver() {
    let short = repro_lifetime_at_receiver(Duration::from_millis(600)).await;
    let control = repro_lifetime_at_receiver(Duration::from_millis(1600)).await;
    println!("observed: sender had 600 ms left: X keeps the record for {short:?}");
    println!("observed: sender had 1600 ms left: X keeps the record for {control:?}");
    assert!(
        short <= Duration::from_secs(2),
        "a record with 600 ms left is kept for {short:?} by the receiver"
    );
    assert!(control <= Duration::from_secs(3));
}

/// A lifetime above `u32::MAX` seconds must not wrap on the wire. (On master 2^32 + 7 seconds
/// arrive as 6; without the wrap the receiver's own record TTL, 48 h, bounds it.)
#[tokio::test]
async fn repro_long_lifetime_does_not_wrap_at_the_receiver() {
    let kept = repro_lifetime_at_receiver(Duration::from_secs(u32::MAX as u64 + 8)).await;
    println!("observed: sender had 2^32 + 7 s left: X keeps the record for {kept:?}");
    assert!(
        kept > Duration::from_secs(3600),
        "a record with more than 136 years left is kept for {kept:?} by the receiver"
    );
}
```

</details>

**Impact.**
- **Who triggers it.** It needs an honest rust-libp2p sender whose record is in its last second when the
  message is encoded. That happens when a PUT_VALUE request (a replication, a publication or a
  `put_record_to`) or a GET_VALUE reply carries such a record. The record is encoded some time after the send
  is decided: a replication or publication first runs a lookup.
- **No adversarial angle.** A dishonest sender can write `ttl = 0` anyway, and the same holds for records from
  go-libp2p and js-libp2p peers, which never send the field.
- **Which records reach their last second.** With the default configuration, a record whose publisher stays
  online is republished every 22 h with a 48 h TTL, so its stored copies do not come near their deadline. The
  records that do are those whose publisher stopped republishing them, and records stored with an explicit
  short `expires`.
- **What happens.** A PUT_VALUE receiver stores the record with its own record TTL (`record_received`,
  `behaviour.rs:1864–1869`): 48 h by default, shortened by `exp_decrease` on nodes far from the key. A
  GET_VALUE requester sees the record with `expires: None`. If it writes the record back with
  `put_record_to`, that method gives it the local record TTL (`behaviour.rs:919–921`).
- **What does not happen.** There is no crash, and no data is lost.
- **The wrap, a minor edge case.** Above `u32::MAX` seconds the cast wraps instead of saturating: a record with
  2^32 + 7 seconds left arrives with 6. It needs a lifetime of more than 136 years, set by the application through `Record`'s `expires` field or
  a record TTL above `u32::MAX` seconds.

**Related.**
- [#6728](https://github.com/libp2p/rust-libp2p/pull/6728) (open) makes `record_received` keep a received
  expiry when no local record TTL is set. On master, a receiver with `record_ttl = None` already drops every
  received expiry, so this issue shows only on receivers that have a record TTL. Once #6728 is merged, a
  receiver without one would keep such a record forever.
- [#5856](https://github.com/libp2p/rust-libp2p/pull/5856) (closed on 2026-12-09 without being merged) moved
  `Record::expires` to `SystemTime` and rewrote these lines, keeping the floor. A successor would need the
  same rounding.

### Expected behavior

A record that still has time left is sent with a positive `ttl`, so the receiver gives it a deadline close to
the sender's. A lifetime above `u32::MAX` seconds is sent as `u32::MAX`, not as its low 32 bits.

### Actual behavior

A record with less than a second left is sent with `ttl = 0`. The receiver reads that as "does not expire" and
stores the record with its own record TTL, 48 h by default. A lifetime of 2^32 + 7 seconds is cut to its low 32 bits
and arrives as 6 seconds.

### Relevant log output

Master 7105dc9, rustc 1.98.1, `cargo test -p libp2p-kad --lib repro_ -- --nocapture --test-threads 1`:

```
running 2 tests
test behaviour::test::repro_long_lifetime_does_not_wrap_at_the_receiver ... observed: sender had 2^32 + 7 s left: X keeps the record for 5.999803552s
thread 'behaviour::test::repro_long_lifetime_does_not_wrap_at_the_receiver' (3999514) panicked at protocols/kad/src/behaviour/test.rs:1765:5:
a record with more than 136 years left is kept for 5.999803552s by the receiver
FAILED
test behaviour::test::repro_subsecond_lifetime_stays_finite_at_the_receiver ... observed: sender had 600 ms left: X keeps the record for 172799.999932357s
observed: sender had 1600 ms left: X keeps the record for 999.807742ms
thread 'behaviour::test::repro_subsecond_lifetime_stays_finite_at_the_receiver' (3999516) panicked at protocols/kad/src/behaviour/test.rs:1752:5:
a record with 600 ms left is kept for 172799.999932357s by the receiver
FAILED
test result: FAILED. 0 passed; 2 failed; 0 ignored; 0 measured; 73 filtered out; finished in 0.03s
```

### Possible Solution

**Fix.**
- The patch rounds the seconds left up and saturates at `u32::MAX`. A record with time left is written with at
  least 1, and a long lifetime with `u32::MAX`.
- Rounding up gives the receiver at most one second more than the sender had left. The relative encoding
  already has that much slack, since the lifetime is encoded some time after the send is decided.
- A record past its deadline is still written with 1, as before, and one without a deadline with 0.

**Formally verified fix.** We implemented the repair in our Verus port. Verus now proves that a record whose
deadline is still ahead when the handler encodes it is sent with a lifetime. What was an assumption (that
encoding never happens in a record's last second) is now a lemma proved from the new code. It relies on two
trusted facts: that a second is a positive number of clock ticks, and std's documentation that
`Duration::subsec_nanos` is below a second. `record_to_proto` verifies with no overflow, and the bound that the
written lifetime is at most the time left plus a second is reproved for rounding up and saturation. With the
patch on master 7105dc9, the crate's 73 library tests and the two tests above pass (75 passed), with the values
of the table's last column:

```
observed: sender had 1600 ms left: X keeps the record for 1.999244518s
observed: sender had 2^32 + 7 s left: X keeps the record for 172799.999733409s
observed: sender had 600 ms left: X keeps the record for 999.184236ms
```

<details><summary>Patch against master 7105dc9</summary>

```diff
diff --git a/protocols/kad/src/protocol.rs b/protocols/kad/src/protocol.rs
index 15c9e02..15f372f 100644
--- a/protocols/kad/src/protocol.rs
+++ b/protocols/kad/src/protocol.rs
@@ -598,7 +598,18 @@ fn record_to_proto(record: Record) -> proto::Record {
             .map(|t| {
                 let now = Instant::now();
                 if t > now {
-                    (t - now).as_secs() as u32
+                    // The whole seconds left, rounded up and saturated at `u32::MAX`, so that
+                    // a record with time left is never written with 0, which means "does not
+                    // expire", and a long lifetime does not wrap.
+                    let left = t - now;
+                    let secs = left.as_secs();
+                    if secs >= u32::MAX as u64 {
+                        u32::MAX
+                    } else if left.subsec_nanos() > 0 {
+                        secs as u32 + 1
+                    } else {
+                        secs as u32
+                    }
                 } else {
                     1 // because 0 means "does not expire"
                 }
```

</details>

### Version

rust-libp2p `master` 7105dc9 (2026-12-11), `libp2p-kad` 0.50.0 (unreleased). The code quoted above is the same
in the released `libp2p-kad` 0.49.0.

### Would you like to work on fixing this bug?

Yes
