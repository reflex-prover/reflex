# kad: ADD_PROVIDER is still sent after `stop_providing`, by a running publication and by the periodic republication

### Summary

`stop_providing(key)` only removes the node's own provider record from the store. Publications of the key
that are already under way carry on: the one `start_providing` started, a republication the provider job
started, and a republication the job has yet to start from the snapshot it took when its run began. Each
looks up the key's closest peers and then sends them ADD_PROVIDER, and the peers store the node as a provider
of a key it no longer provides.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying
rust-libp2p's Kademlia behaviour against a model of the libp2p Kademlia DHT specification and the Kademlia paper
with [Verus](https://github.com/verus-lang/verus), and the verifier could not prove, for this code path, that
the node still provides the key when it sends an ADD_PROVIDER. The model's send step requires it: after
`StopProviding(key)` and until a new `StartProviding(key)`, the node sends no ADD_PROVIDER for the key. The
tests below reproduce the behaviour on both paths on master.

**Verified version.** The verified port of libp2p-kad and its proof are public in [ReFlex](https://github.com/reflex-prover/reflex): [`src/ports/kad`](https://github.com/reflex-prover/reflex/tree/main/src/ports/kad), with a [summary of what is proved and what is trusted](https://github.com/reflex-prover/reflex/blob/main/docs/ghost-log/libp2p/verification-summary.md) and [the record of the verified fixes](https://github.com/reflex-prover/reflex/blob/main/docs/ghost-log/libp2p/fixes.md). The method is described in [the paper](https://arxiv.org/abs/2612.17672).

**LLM disclosure:** LLM tools helped us write the proof annotations, the tests and this text. The finding comes
from the verification.

**Where.** `protocols/kad/src/behaviour.rs`, `stop_providing` (lines 1047–1054 on master 7105dc9; the same
in libp2p-kad 0.49.0):

```rust
/// Stops the local node from announcing that it is a provider for the given key.
///
/// This is a local operation. The local node will still be considered as a
/// provider for the key by other nodes until these provider records expire.
pub fn stop_providing(&mut self, key: &record::Key) {
    self.store
        .remove_provider(key, self.kbuckets.local_key().preimage());
}
```

When a publication's lookup ends, `query_finished` turns it into its ADD_PROVIDER phase (lines 1557–1576).
`poll` then hands the request to each peer the pool returns, without looking at the store (lines
2640–2666):

```rust
QueryPoolState::Waiting(Some((query, peer_id))) => {
    let event = query.info.to_request(query.id());
    // TODO: AddProvider requests yield no response, so the query completes
    // as soon as all requests have been sent. [...]
    if let QueryInfo::AddProvider {
        phase: AddProviderPhase::AddProvider { .. },
        ..
    } = &query.info
    {
        query.on_success(&peer_id, vec![])
    }

    if self.connected_peers.contains(&peer_id) {
        self.queued_events.push_back(ToSwarm::NotifyHandler {
            peer_id,
            event,
            handler: NotifyHandler::Any,
        });
    } else if &peer_id != self.kbuckets.local_key().preimage() {
        query.pending_rpcs.push((peer_id, event));
        self.queued_events.push_back(ToSwarm::Dial {
            opts: DialOpts::peer_id(peer_id).build(),
        });
    }
}
```

The provider job hands out copies from its snapshot of `store.provided()` (`protocols/kad/src/jobs.rs`,
lines 310–326), and `Behaviour::poll` starts a republication for each (`behaviour.rs`, lines 2559–2570).
The snapshot is not checked against the store either. The application cannot cancel a running publication:
`QueryMut::finish` (lines 3377–3381) ends the lookup, and `query_finished` then moves on to announcing.

The first sentence of the method's documentation, "Stops the local node from announcing that it is a
provider for the given key", does not hold while a publication of the key runs. Its second sentence accepts
that records already placed at other nodes stay until they expire; these records are placed, or renewed,
after the call. `start_providing`'s documentation (lines 1012–1013) says the same: "A provider record may
be removed from local storage and thus no longer re-published by calling [`Behaviour::stop_providing`]."

**Scenario.**
1. The application calls `start_providing(key)`. The node stores its own provider record and starts a
   publication: a lookup of the key's closest peers, then an ADD_PROVIDER to each.
2. While the lookup runs, the application calls `stop_providing(&key)`. The node's provider record is removed
   from the store; the publication is not touched.
3. The lookup ends, and the node sends ADD_PROVIDER to the closest peers. They store the node as a provider
   of the key for the provider record TTL (48 h by default).

The periodic republication has the same window, every 12 hours by default and for every provided key: from
the moment the provider job takes its snapshot until the last republication of that run has announced.

**Reproduction.** Two tests with in-memory swarms in server mode, periodic bootstrap off.
- Running publication: X knows Y. X calls `start_providing(key)` and at once `stop_providing(&key)`. Both
  swarms run for two seconds. The publication ends, Y receives X's ADD_PROVIDER, and Y stores X as a
  provider of the key.

- Periodic republication: X provides two keys, and both initial publications have ended. 99 queries to a
  peer Z that is never polled leave the background jobs a budget of one query (`JOBS_MAX_QUERIES` is 100).
  The provider job's run starts (the test calls the crate-internal `asap()` instead of waiting 12 hours),
  snapshots both keys and starts one republication. X then stops providing both keys. The started
  republication announces its key. Once Z's queries time out, the job hands out the other key from its
  snapshot and announces that one too.

ADD_PROVIDERs Y receives after the stop, in the second test:

| | from the started republication | from the key left in the job's snapshot |
|---|---|---|
| master 7105dc9 (2026-12-16, 1 run) | 1 | 1 |
| the patch below on 7105dc9, a check when the announcement is queued (1 run) | 0 | 0 |
| master c449090 (2026-10, 6 of 6 runs) | 1 | 1 |
| on c449090: the job checks the store when it hands out a key, nothing else (3 of 3 runs) | 1 | 0 |
| on c449090: the patch below (7 of 7 runs) | 0 | 0 |

A check in the job alone leaves the republications already started; the check when the announcement is
queued covers both.

The tests assert the correct behaviour: after `stop_providing`, Y receives no ADD_PROVIDER from X. Both fail
on master 7105dc9 (output below) and pass with the patch below.

To run them, append the tests to `protocols/kad/src/behaviour/test.rs` (the second reads the behaviour's
private `add_provider_job` field) and run `cargo test -p libp2p-kad --lib repro_ -- --nocapture`. They take
about 10 s.

<details><summary>Tests</summary>

```rust
// After `stop_providing`, the publication that `start_providing` started must not announce the
// local node. X knows Y; X calls `start_providing(key)` and at once `stop_providing(&key)`. X's own
// provider record is gone, so Y must receive no ADD_PROVIDER and must not store X as a provider of
// the key. The test asserts the correct behaviour, so it fails on master.
#[tokio::test]
async fn repro_no_announcement_after_stop_providing() {
    use libp2p_swarm_test::SwarmExt;

    fn kad(k: identity::Keypair) -> Behaviour<MemoryStore> {
        let local = k.public().to_peer_id();
        let mut cfg = Config::new(PROTOCOL_NAME);
        cfg.set_periodic_bootstrap_interval(None);
        Behaviour::with_config(local, MemoryStore::new(local), cfg)
    }
    let run = async {
        let mut x = Swarm::new_ephemeral_tokio(kad);
        let mut y = Swarm::new_ephemeral_tokio(kad);
        x.listen().with_memory_addr_external().await;
        let (yaddr, _) = y.listen().with_memory_addr_external().await;
        x.behaviour_mut().set_mode(Some(Mode::Server));
        y.behaviour_mut().set_mode(Some(Mode::Server));
        let (xid, yid) = (*x.local_peer_id(), *y.local_peer_id());
        x.behaviour_mut().add_address(&yid, yaddr);
        x.connect(&mut y).await;

        let key = Key::new(&b"stopped-provider".to_vec());
        let qid = x.behaviour_mut().start_providing(key.clone()).unwrap();
        x.behaviour_mut().stop_providing(&key);
        let x_provides = x
            .behaviour_mut()
            .store_mut()
            .provided()
            .any(|p| p.key == key);

        // Both swarms run for 2 s: the announcement goes out in the poll that ends the publication,
        // so Y must be driven past the publication's end.
        let (mut finished, mut announced) = (false, false);
        let deadline = tokio::time::sleep(Duration::from_secs(2));
        tokio::pin!(deadline);
        loop {
            tokio::select! {
                _ = &mut deadline => break,
                ev = x.next_swarm_event() => {
                    if let SwarmEvent::Behaviour(Event::OutboundQueryProgressed {
                        id, result: QueryResult::StartProviding(_), step, ..
                    }) = ev {
                        finished |= id == qid && step.last;
                    }
                }
                ev = y.next_swarm_event() => {
                    if let SwarmEvent::Behaviour(Event::InboundRequest {
                        request: InboundRequest::AddProvider { .. },
                    }) = ev {
                        announced = true;
                    }
                }
            }
        }
        let stored_at_y = y
            .behaviour_mut()
            .store_mut()
            .providers(&key)
            .iter()
            .any(|p| p.provider == xid);
        (x_provides, finished, announced, stored_at_y)
    };
    let (x_provides, finished, announced, stored_at_y) =
        tokio::time::timeout(Duration::from_secs(30), run)
            .await
            .expect("the scenario completes within 30 s");
    println!(
        "observed: X called start_providing(key) and then stop_providing(&key): X still provides \
         the key = {x_provides}, the publication finished = {finished}, Y received ADD_PROVIDER = \
         {announced}, Y stores X as a provider = {stored_at_y}"
    );
    assert!(!x_provides && finished, "X stopped providing and its publication ended");
    assert!(
        !announced && !stored_at_y,
        "X stopped providing the key and was still announced to Y"
    );
}

// The same for the periodic republication. X provides k1 and k2, and the initial publications have ended.
// 99 queries to a silent peer Z leave the background jobs room for one more query
// (`JOBS_MAX_QUERIES` is 100), so the provider job's run snapshots both keys and starts one
// republication. X then stops providing both keys, so Y must receive no ADD_PROVIDER after that.
// On master the started republication announces its key when its lookup ends; once Z's queries
// time out, the job hands out the key left in its snapshot and announces it too. The test asserts
// the correct behaviour, so it fails on master.
#[tokio::test]
async fn repro_no_republication_after_stop_providing() {
    use libp2p_swarm_test::SwarmExt;

    fn kad(k: identity::Keypair, x: bool) -> Behaviour<MemoryStore> {
        let local = k.public().to_peer_id();
        let mut cfg = Config::new(PROTOCOL_NAME);
        cfg.set_periodic_bootstrap_interval(None);
        cfg.set_query_timeout(Duration::from_secs(3));
        cfg.set_replication_interval(None);
        cfg.set_publication_interval(None);
        if x {
            cfg.set_provider_publication_interval(Some(Duration::from_secs(3600)));
            // X's routing table holds only Y: Z must not join the lookups.
            cfg.set_kbucket_inserts(BucketInserts::Manual);
        } else {
            cfg.set_provider_publication_interval(None);
            // Y reports each ADD_PROVIDER with its record, so the test sees the key.
            cfg.set_record_filtering(StoreInserts::FilterBoth);
        }
        Behaviour::with_config(local, MemoryStore::new(local), cfg)
    }
    let run = async {
        let mut x = Swarm::new_ephemeral_tokio(|k| kad(k, true));
        let mut y = Swarm::new_ephemeral_tokio(|k| kad(k, false));
        let mut z = Swarm::new_ephemeral_tokio(|k| kad(k, false));
        x.listen().with_memory_addr_external().await;
        let (yaddr, _) = y.listen().with_memory_addr_external().await;
        z.listen().with_memory_addr_external().await;
        for s in [&mut x, &mut y, &mut z] {
            s.behaviour_mut().set_mode(Some(Mode::Server));
        }
        let (yid, zid) = (*y.local_peer_id(), *z.local_peer_id());
        x.behaviour_mut().add_address(&yid, yaddr);
        x.connect(&mut y).await;
        x.connect(&mut z).await; // Z is never polled again: requests to it wait for the timeout

        let keys = [Key::new(&b"provided-1".to_vec()), Key::new(&b"provided-2".to_vec())];
        for k in &keys {
            x.behaviour_mut().start_providing(k.clone()).unwrap();
        }
        // The initial publications run to their end.
        let mut published = 0;
        let deadline = tokio::time::sleep(Duration::from_secs(2));
        tokio::pin!(deadline);
        loop {
            tokio::select! {
                _ = &mut deadline => break,
                ev = x.next_swarm_event() => {
                    if let SwarmEvent::Behaviour(Event::OutboundQueryProgressed {
                        result: QueryResult::StartProviding(Ok(_)), ..
                    }) = ev {
                        published += 1;
                    }
                }
                _ = y.next_swarm_event() => {}
            }
        }
        // The provider job's run starts (now, not in 12 h) with room for one republication.
        for i in 0..99u32 {
            let filler = Record::new(Key::new(&i.to_be_bytes().to_vec()), b"filler".to_vec());
            x.behaviour_mut()
                .put_record_to(filler, std::iter::once(zid), Quorum::One);
        }
        x.behaviour_mut().add_provider_job.as_mut().unwrap().asap();
        let deadline = tokio::time::sleep(Duration::from_millis(300));
        tokio::pin!(deadline);
        loop {
            tokio::select! {
                _ = &mut deadline => break,
                _ = x.next_swarm_event() => {}
            }
        }
        let started: Vec<Key> = x
            .behaviour_mut()
            .iter_queries()
            .filter_map(|q| match q.info() {
                QueryInfo::AddProvider { key, .. } => Some(key.clone()),
                _ => None,
            })
            .collect();
        for k in &keys {
            x.behaviour_mut().stop_providing(k);
        }
        let provides = x.behaviour_mut().store_mut().provided().count();
        // ADD_PROVIDERs Y receives after the stop, for the started republication and for the
        // key left in the job's snapshot.
        let (mut from_started, mut from_snapshot) = (0, 0);
        let deadline = tokio::time::sleep(Duration::from_secs(6));
        tokio::pin!(deadline);
        loop {
            tokio::select! {
                _ = &mut deadline => break,
                _ = x.next_swarm_event() => {}
                ev = y.next_swarm_event() => {
                    if let SwarmEvent::Behaviour(Event::InboundRequest {
                        request: InboundRequest::AddProvider { record: Some(r) },
                    }) = ev {
                        if started.contains(&r.key) {
                            from_started += 1;
                        } else {
                            from_snapshot += 1;
                        }
                    }
                }
            }
        }
        (published, started.len(), provides, from_started, from_snapshot)
    };
    let (published, started, provides, from_started, from_snapshot) =
        tokio::time::timeout(Duration::from_secs(30), run)
            .await
            .expect("the scenario completes within 30 s");
    println!(
        "observed: {published} initial publications ended; the job's run started {started} republication; X stopped providing both keys (X still provides {provides} keys); ADD_PROVIDERs Y received after the stop: from the started republication = {from_started}, from the key left in the job's snapshot = {from_snapshot}"
    );
    assert!(published == 2 && started == 1 && provides == 0, "the scenario was set up");
    assert_eq!(
        (from_started, from_snapshot),
        (0, 0),
        "X stopped providing both keys and was still announced to Y"
    );
}
```

</details>

**Impact.**
- Who can trigger it: only the local application's own call sequence, `stop_providing` while a publication
  of the key is under way. The default configuration is affected.
- When: a publication is under way for the seconds its lookup takes after `start_providing`. A republication
  is under way after each run of the provider job (every 12 hours by default), for every provided key. If the
  job's run waits for query budget, the window lasts until the job reaches the key.
- What happens: the closest peers, up to 20, store the node as a provider of the key, or renew its record,
  for the provider record TTL (48 hours by default; `behaviour.rs`, line 1959). They return it in
  GET_PROVIDERS replies until it expires. The node's own store is not affected; nothing crashes.
- We did not measure how often this occurs on the public DHT.

**Related.**
- [#6196](https://github.com/libp2p/rust-libp2p/pull/6196) (open since 2025-11, unreviewed) changes the same block: it
  removes the early `query.on_success` and completes a peer when the handler reports the request as sent.
  If it lands, a skipped announcement must still complete its peer, by calling `on_success` (or
  `on_failure`) where the patch skips it. Otherwise the query waits for an event that never comes, until it
  times out.

### Expected behavior

After `stop_providing(key)` returns, the node sends no ADD_PROVIDER for `key`, as the method's documentation
says ("Stops the local node from announcing that it is a provider for the given key"), until the application
calls `start_providing(key)` again. Records that other nodes already hold stay until they expire.

### Actual behavior

A publication or republication of the key that is under way when `stop_providing` is called still sends its
ADD_PROVIDER requests, and so does a republication the provider job starts afterwards from its snapshot. The
closest peers store or renew the node as a provider of the key.

### Relevant log output

Master 7105dc9, rustc 1.98.1, `cargo test -p libp2p-kad --lib repro_ -- --nocapture --test-threads 1`:

```
running 2 tests
test behaviour::test::repro_no_announcement_after_stop_providing ... observed: X called start_providing(key) and then stop_providing(&key): X still provides the key = false, the publication finished = true, Y received ADD_PROVIDER = true, Y stores X as a provider = true
thread 'behaviour::test::repro_no_announcement_after_stop_providing' (134683) panicked at protocols/kad/src/behaviour/test.rs:1766:5:
X stopped providing the key and was still announced to Y
FAILED
test behaviour::test::repro_no_republication_after_stop_providing ... observed: 2 initial publications ended; the job's run started 1 republication; X stopped providing both keys (X still provides 0 keys); ADD_PROVIDERs Y received after the stop: from the started republication = 1, from the key left in the job's snapshot = 1
thread 'behaviour::test::repro_no_republication_after_stop_providing' (134687) panicked at protocols/kad/src/behaviour/test.rs:1896:5:
assertion `left == right` failed: X stopped providing both keys and was still announced to Y
  left: (1, 1)
 right: (0, 0)
FAILED
test result: FAILED. 0 passed; 2 failed; 0 ignored; 0 measured; 73 filtered out; finished in 10.33s
```

### Possible Solution

**Fix.**
- The patch checks when an announcement is queued. When the pool hands out a peer for a publication's
  ADD_PROVIDER phase, the request is queued for the handler (or parked in `pending_rpcs` for a dial) only if
  the store still holds the node's own provider record for the key; otherwise it is skipped. The check covers
  `start_providing`'s publications and the job's republications, which share this code.
- What it does not cover: an announcement queued before the stop. If `stop_providing` runs after the
  `NotifyHandler` was pushed to the behaviour's event queue, or after the request was parked in
  `pending_rpcs` waiting for a dial, a later `poll` (or the new connection) still hands it to the handler.
  With the patch, no announcement is created after the stop; those already queued may still go out. To stop
  them too, `stop_providing` would also have to drop the key's queued ADD_PROVIDER events and parked requests;
  the patch does not do this.
- The peer was already counted by `on_success` (unchanged), so the publication runs to its end. It still
  reports `QueryResult::StartProviding(Ok(..))` (or `RepublishProvider(Ok(..))`), as on master, although
  nothing was announced. Reporting the stop instead would need a new `AddProviderError` variant.
- Starting to provide the key again while the publication runs resumes the remaining announcements. The
  check costs one store lookup per announcement; no public API changes.
- Finishing the key's queries in `stop_providing` would not do: a publication finished in its lookup phase
  moves on to announcing (`query_finished` turns it into the ADD_PROVIDER phase with the peers found so far).
- A check where the provider job hands out a key would also save the lookup. On its own it does not stop the
  announcement (see the table).

**Formally verified fix.** We implemented the repair in our Verus port, and Verus now proves that every
ADD_PROVIDER the behaviour queues is for a key the node provides at that moment. Hence, after
`StopProviding(key)` and until a new `StartProviding(key)`, the node queues no ADD_PROVIDER for the key. Our
model takes the moment an announcement is queued as its send; delivery to the handler comes later and is the
transport's (an announcement queued before the stop is a send before the stop in the model). The
precondition on `stop_providing` that the proof needed before (no publication of the key running) and the
invariant behind it are gone, so `stop_providing` can be called at any time. The port also skips a stopped
key where the provider job hands it out, because the model starts a republication only for a key the node
provides. The property above rests on the check when the announcement is queued. With the patch on master 7105dc9, the crate's 73
library tests and the two tests above pass (75 passed): the publications still finish, and Y receives no
ADD_PROVIDER after the stop:

```
observed: X called start_providing(key) and then stop_providing(&key): X still provides the key = false, the publication finished = true, Y received ADD_PROVIDER = false, Y stores X as a provider = false
observed: 2 initial publications ended; the job's run started 1 republication; X stopped providing both keys (X still provides 0 keys); ADD_PROVIDERs Y received after the stop: from the started republication = 0, from the key left in the job's snapshot = 0
```

<details><summary>Patch against master 7105dc9</summary>

```diff
diff --git a/protocols/kad/src/behaviour.rs b/protocols/kad/src/behaviour.rs
index c1fa242..19d7de1 100644
--- a/protocols/kad/src/behaviour.rs
+++ b/protocols/kad/src/behaviour.rs
@@ -2652,6 +2652,29 @@ where
                             query.on_success(&peer_id, vec![])
                         }
 
+                        // Queue a provider announcement only while the local node
+                        // still provides the key, i.e. while its own provider record
+                        // is in the store. Announcements queued before
+                        // `stop_providing` (or parked for a dial) may still be
+                        // sent.
+                        let announces = match &query.info {
+                            QueryInfo::AddProvider {
+                                key,
+                                phase: AddProviderPhase::AddProvider { .. },
+                                ..
+                            } => {
+                                let local_id = self.kbuckets.local_key().preimage();
+                                self.store
+                                    .providers(key)
+                                    .iter()
+                                    .any(|p| &p.provider == local_id)
+                            }
+                            _ => true,
+                        };
+                        if !announces {
+                            continue;
+                        }
+
                         if self.connected_peers.contains(&peer_id) {
                             self.queued_events.push_back(ToSwarm::NotifyHandler {
                                 peer_id,
```

</details>

### Version

rust-libp2p `master` 7105dc9 (2026-12-11), `libp2p-kad` 0.50.0 (unreleased). The code quoted above is the same
in the released `libp2p-kad` 0.49.0.

### Would you like to work on fixing this bug?

Yes
