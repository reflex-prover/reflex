# kad: `put_record_to` counts a repeated destination in the quorum, which the query then cannot reach

### Summary

`put_record_to(record, peers, quorum)` evaluates the quorum over `peers.len()`, repeats included, and hands the
peers to a fixed-peer query that contacts each distinct peer once. A destination named twice is required twice
and asked once. With `[P, P]` and `Quorum::All`, two acknowledgements are required and only one can come: the
put is reported as `QuorumFailed` although every destination acknowledged the record.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying
rust-libp2p's Kademlia behaviour against a model of the libp2p Kademlia DHT specification and the Kademlia paper
with [Verus](https://github.com/verus-lang/verus), and the verifier could not prove, for this code path, that
the number of acknowledgements a publication requires is at most the number of distinct destinations. The test
below reproduces the behaviour on master.

**Verified version.** The verified port of libp2p-kad and its proof are public in [ReFlex](https://github.com/reflex-prover/reflex): [`src/ports/kad`](https://github.com/reflex-prover/reflex/tree/main/src/ports/kad), with a [summary of what is proved and what is trusted](https://github.com/reflex-prover/reflex/blob/main/docs/ghost-log/libp2p/verification-summary.md) and [the record of the verified fixes](https://github.com/reflex-prover/reflex/blob/main/docs/ghost-log/libp2p/fixes.md). The method is described in [the paper](https://arxiv.org/abs/2612.17672).

**LLM disclosure:** LLM tools helped us write the proof annotations, the test and this text. The finding comes
from the verification.

**Where.** `protocols/kad/src/behaviour.rs`, `put_record_to` (lines 907–932 on master 7105dc9; the same in
libp2p-kad 0.49.0):

```rust
    pub fn put_record_to<I>(&mut self, mut record: Record, peers: I, quorum: Quorum) -> QueryId
    where
        I: ExactSizeIterator<Item = PeerId>,
    {
        let quorum = if peers.len() > 0 {
            quorum.eval(NonZeroUsize::new(peers.len()).expect("> 0"))
```

The peers then go to `self.queries.add_fixed(peers, info)` (line 932). `FixedPeersIter::next` keeps one entry
per peer (`query/peers/fixed.rs`, line 147: `Entry::Occupied(_) => {} // skip duplicates`), while the
`PutRecordRes` arm counts one acknowledgement per answer against the quorum (`success.len() >= quorum`, line
2528).

This contradicts the method's documentation (lines 892–893): "The given [`Quorum`] is understood in the
context of the total number of distinct peers given." `Quorum` itself "specifies the minimum number of distinct
nodes that must be successfully contacted in order for a query to succeed" (lines 2718–2720). The libp2p
Kademlia DHT specification does not cover `put_record_to`, which the crate documents as "not a regular
Kademlia DHT operation" (line 897).

**Scenario.**
1. The application calls `put_record_to(record, [P, P], Quorum::All)`.
2. The quorum is evaluated over 2 entries: 2 acknowledgements are required.
3. The fixed-peer query skips the repeated entry and sends P one `PUT_VALUE` request.
4. P acknowledges it. The query has no peer left, and the put ends with
   `QuorumFailed { success: [P], quorum: 2 }`.

**Reproduction.** One test drives a `Behaviour` that knows one peer P and is connected to it.
`put_record_to(record, [P, P], Quorum::All)` sends P one `PUT_VALUE` request; P acknowledges it (the
acknowledgement is handed back through `on_connection_handler_event` with the request's query id, as the
handler does). The test asserts that the put ends with `Ok`. It fails on master 7105dc9 (output below) and
passes with the patch below.

To run it, append the module to `protocols/kad/src/behaviour/test.rs` and run
`cargo test -p libp2p-kad --lib repro_ -- --nocapture`.

<details><summary>Test module</summary>

```rust
/// `put_record_to` counts a repeated destination in the quorum. The test asserts the correct
/// behaviour, so it fails on master and passes with the fix.
mod repro_put_quorum {
    use super::*;

    /// A configuration that runs no periodic job and no automatic bootstrap.
    fn repro_config() -> Config {
        let mut cfg = Config::new(PROTOCOL_NAME);
        cfg.set_replication_interval(None)
            .set_publication_interval(None)
            .set_provider_publication_interval(None)
            .set_periodic_bootstrap_interval(None)
            .set_automatic_bootstrap_throttle(None);
        cfg
    }

    /// A behaviour that knows `remote` and has a connection to it, so that a request to it is
    /// handed to its handler at once instead of being parked for a dial.
    fn repro_node(remote: PeerId) -> Behaviour<MemoryStore> {
        let local = PeerId::random();
        let mut node = Behaviour::with_config(local, MemoryStore::new(local), repro_config());
        let address: Multiaddr = "/memory/7000".parse().unwrap();
        node.add_address(&remote, address.clone());
        node.on_swarm_event(FromSwarm::ConnectionEstablished(ConnectionEstablished {
            peer_id: remote,
            connection_id: ConnectionId::new_unchecked(0),
            endpoint: &ConnectedPoint::Dialer {
                address,
                role_override: Endpoint::Dialer,
                port_use: PortUse::Reuse,
            },
            failed_addresses: &[],
            other_established: 0,
        }));
        node
    }

    /// Polls the behaviour until it is idle. Returns the events it produced for the application and
    /// the requests it handed to the handlers (each carries the token the handler returns with the
    /// reply).
    fn repro_drain(node: &mut Behaviour<MemoryStore>) -> (Vec<Event>, Vec<(PeerId, HandlerIn)>) {
        let mut cx = Context::from_waker(Waker::noop());
        let mut events = Vec::new();
        let mut requests = Vec::new();
        for _ in 0..64 {
            match NetworkBehaviour::poll(node, &mut cx) {
                Poll::Ready(ToSwarm::GenerateEvent(event)) => events.push(event),
                Poll::Ready(ToSwarm::NotifyHandler { peer_id, event, .. }) => {
                    requests.push((peer_id, event))
                }
                Poll::Ready(_) => {}
                Poll::Pending => return (events, requests),
            }
        }
        panic!("the behaviour did not reach idle");
    }

    /// `put_record_to(record, [P, P], Quorum::All)`: the query contacts P once, and P's
    /// acknowledgement must complete the put. (On master the quorum is evaluated over the two
    /// entries, 2 required, and the acknowledgement leaves the put one short.)
    #[test]
    fn repro_put_quorum_counts_distinct_destinations() {
        let p = PeerId::random();
        let mut node = repro_node(p);
        let key = Key::new(&b"distinct-quorum");
        let value = vec![1, 2, 3];
        let id = node.put_record_to(
            Record::new(key.clone(), value.clone()),
            vec![p, p].into_iter(),
            Quorum::All,
        );
        let (_, requests) = repro_drain(&mut node);
        let token = match requests.as_slice() {
            [(peer, HandlerIn::PutRecord { query_id, .. })] if peer == &p => *query_id,
            other => panic!("expected one PUT_VALUE request to P, got {other:?}"),
        };

        // P acknowledges the record.
        NetworkBehaviour::on_connection_handler_event(
            &mut node,
            p,
            ConnectionId::new_unchecked(0),
            HandlerEvent::PutRecordRes {
                key,
                value,
                query_id: token,
            },
        );
        let (events, _) = repro_drain(&mut node);
        let outcome = events
            .into_iter()
            .find_map(|e| match e {
                Event::OutboundQueryProgressed {
                    id: qid,
                    result: QueryResult::PutRecord(r),
                    step,
                    ..
                } if qid == id && step.last => Some(r),
                _ => None,
            })
            .expect("the put ended");
        let summary = match &outcome {
            Ok(_) => "Ok".to_string(),
            Err(PutRecordError::QuorumFailed {
                success, quorum, ..
            }) => format!(
                "Err(QuorumFailed {{ success: {} peer(s), quorum: {quorum} }})",
                success.len()
            ),
            Err(e) => format!("Err({e:?})"),
        };
        println!(
            "observed: put_record_to(record, [P, P], Quorum::All), P contacted once and acknowledged: {summary}"
        );
        assert!(
            outcome.is_ok(),
            "every distinct destination acknowledged the record, and the put failed"
        );
    }
}
```

</details>

**Impact.** It needs the local application to pass the same peer more than once. With `Quorum::All` the put
is then always reported as failed; with `Quorum::N` or `Quorum::Majority`, whenever the repeats raise the
required count above the number of distinct peers. The record is still sent to every distinct peer once; only
the reported outcome is wrong. No remote peer can cause it.

### Expected behavior

The quorum is evaluated over the distinct peers given, as the method's documentation says. With `[P, P]` and
`Quorum::All`, one acknowledgement from P completes the put with `Ok`.

### Actual behavior

Two acknowledgements are required, P is asked once, and the put ends with `QuorumFailed` although every
destination acknowledged the record.

### Relevant log output

Master 7105dc9, rustc 1.98.1, `cargo test -p libp2p-kad --lib repro_ -- --nocapture --test-threads 1`:

```
running 1 test
test behaviour::test::repro_put_quorum::repro_put_quorum_counts_distinct_destinations ... observed: put_record_to(record, [P, P], Quorum::All), P contacted once and acknowledged: Err(QuorumFailed { success: 1 peer(s), quorum: 2 })
thread 'behaviour::test::repro_put_quorum::repro_put_quorum_counts_distinct_destinations' (4064014) panicked at protocols/kad/src/behaviour/test.rs:1804:9:
every distinct destination acknowledged the record, and the put failed
FAILED
test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 73 filtered out; finished in 0.00s
```

### Possible Solution

**Fix.** The patch drops repeated destinations before the quorum is evaluated, keeping the first occurrence
of each peer and the caller's order (which decides which peers are contacted first under the parallelism
limit). The same list goes to `add_fixed`. The signature is unchanged.

**Formally verified fix.** We implemented the repair in our Verus port, and Verus now proves that the quorum
is evaluated over the number of distinct destinations, for any list `put_record_to` is given. With the patch
on master 7105dc9, the crate's 73 library tests and the test above pass (74 passed): the required count is 1,
and P's acknowledgement completes the put with `Ok`:

```
observed: put_record_to(record, [P, P], Quorum::All), P contacted once and acknowledged: Ok
```

<details><summary>Patch against master 7105dc9</summary>

```diff
diff --git a/protocols/kad/src/behaviour.rs b/protocols/kad/src/behaviour.rs
index c1fa242..582e40c 100644
--- a/protocols/kad/src/behaviour.rs
+++ b/protocols/kad/src/behaviour.rs
@@ -908,7 +908,11 @@ where
     where
         I: ExactSizeIterator<Item = PeerId>,
     {
-        let quorum = if peers.len() > 0 {
+        // The quorum counts distinct peers, as the query contacts each peer once: a peer named
+        // more than once is kept at its first occurrence.
+        let mut seen = FnvHashSet::default();
+        let peers = peers.filter(|p| seen.insert(*p)).collect::<Vec<_>>();
+        let quorum = if !peers.is_empty() {
             quorum.eval(NonZeroUsize::new(peers.len()).expect("> 0"))
         } else {
             // If no peers are given, we just let the query fail immediately
```

</details>

### Version

rust-libp2p `master` 7105dc9 (2026-12-11), `libp2p-kad` 0.50.0 (unreleased). The code quoted above is the same
in the released `libp2p-kad` 0.49.0.

### Would you like to work on fixing this bug?

Yes
