# kad: with disjoint paths, an answer that arrives after its path has finished is recorded nowhere, and a later path waits for it

### Summary

With disjoint query paths, `ClosestDisjointPeersIter` records the outcome of a request in its shared
`contacted_peers` entry only if the path that sent the request takes it, and a path that has finished takes
nothing. An answer that arrives after that is recorded nowhere: the entry stays `Waiting`, and a path that
reaches the peer later waits for an answer that has already arrived, until its per-peer timeout (10 s by
default). The lookup ends that much later, and its result can lack the peer whose answer was lost.
Separately, when a path other than the sender takes an answer, the callback returns `false`, so the query's
statistics do not count it.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying
rust-libp2p's Kademlia behaviour against a model of the libp2p Kademlia DHT specification and the Kademlia paper
with [Verus](https://github.com/verus-lang/verus), and the verifier could not prove, for this code path, that
the outcome of a request is recorded for the paths that reach the peer later. The tests below reproduce the
behaviour on master.

**Verified version.** The verified port of libp2p-kad and its proof are public in [ReFlex](https://github.com/reflex-prover/reflex): [`src/ports/kad`](https://github.com/reflex-prover/reflex/tree/main/src/ports/kad), with a [summary of what is proved and what is trusted](https://github.com/reflex-prover/reflex/blob/main/docs/ghost-log/libp2p/verification-summary.md) and [the record of the verified fixes](https://github.com/reflex-prover/reflex/blob/main/docs/ghost-log/libp2p/fixes.md). The method is described in [the paper](https://arxiv.org/abs/2612.17672).

**LLM disclosure:** LLM tools helped us write the proof annotations, the tests and this text. The finding comes
from the verification.

**Where.** `protocols/kad/src/query/peers/closest/disjoint.rs`, `on_success` (lines 151–188 on master 7105dc9;
the same in libp2p-kad 0.49.0), lines 164–184:

```rust
            updated = self.iters[*initiated_by].on_success(peer, closer_peers);

            if updated {
                // Mark the response as succeeded for future iterators yielding
                // this peer. [...]
                *response = ResponseState::Succeeded;
            }

            for (i, iter) in &mut self.iters.iter_mut().enumerate() {
                if IteratorIndex(i) != *initiated_by {
                    // [...]
                    // This iterator never triggered an actual request to the
                    // given peer - thus ignore the returned boolean.
                    iter.on_success(peer, std::iter::empty());
                }
            }
```

`on_failure` (lines 108–132) records a failure the same way (lines 116–128). `ClosestPeersIter::on_success` and
`on_failure` return `false` once their path has finished (`closest.rs`, lines 160–162 and 258–260).

In rust-libp2p's design of disjoint paths, all paths start from the same peers (lines 78–82), and a path may
reach a peer that another path has already contacted. It then gets that peer's outcome, but not its closer
peers: from the callbacks above if it is already waiting, or from the shared entry in `next` (lines
224–245). Two things go wrong:

- **No path takes the answer.** The entry stays `Waiting`. The code states the entry's purpose (lines
  354–356): "Keeping track of the response state. In case other iterators later on yield the same peer, they
  can be notified of the response outcome." For a `Waiting` entry, `next` relies on it (lines 230–232): "The
  iterator will be notified later whether the given node was successfully contacted or not." That
  notification never comes. (The callback's own documentation allows `false` here, since no path is waiting.)
- **Another path takes the answer.** The callbacks' documentation (lines 143–150, and 100–107 for
  `on_failure`) says: "If the iterator is currently waiting for a result from `peer`, the iterator state is
  updated and `true` is returned." A path is waiting and takes the answer, but `false` is returned, because
  the results of the other paths are ignored. `Query::on_success` and `on_failure` use the boolean only for
  `QueryStats` (`query.rs`, lines 370–372 and 387–389), so the answer is not counted. In this case, too, the
  entry stays `Waiting` for any path that reaches the peer later.

**Scenario.**
1. The node runs with `Config::disjoint_query_paths(true)` and looks up the 2 closest peers to a key over two
   paths. P1 is nearest to the key and P6 farthest; the routing table holds P5 and P6.
2. Path 0 asks P5 and path 1 asks P6. P5 names P1, P2 and P3, which only path 0 learns; P6 names P4, which only
   path 1 learns.
3. Path 0 asks P1, P2 and P3. P1 and P2 answer: path 0 has its two closest results and finishes, with its
   request to P3 still out.
4. P3 answers. No path takes the answer, and P3's shared entry stays `Waiting`.
5. P4 answers and names P3 to path 1. Path 1 reaches P3, finds the entry `Waiting`, and waits.
6. Every request has been answered, but the lookup ends only 10 s later, when path 1's per-peer timeout
   expires, and its result lacks P3.

**Reproduction.** Two tests drive a `Behaviour` with `disjoint_query_paths(true)` and `parallelism` 2 (two
paths, two requests in flight per path). The behaviour is connected to every peer, and the tests hand each
`FIND_NODE` answer back through `on_connection_handler_event`, as the handler does.

1. `get_n_closest_peers(target, 2)`. P1 is nearest to the target and P6 farthest; the routing table holds P5
   and P6. Path 0 sends to P5, path 1 to P6. P5 names P1, P2, P3 (to path 0 only); P6 names P4 (to path 1
   only). Path 0 sends to P1, P2 and P3 and finishes once P1 and P2 have answered, with its request to P3
   still out. P3's answer then reaches no path. P4 names P3 to path 1, which reaches P3 and waits for it.
   Every request has been answered, but the lookup does not end. It ends 10 s later, when path 1's per-peer
   timeout expires, and its result lacks P3, which answered and is nearer than P4 and P5.
2. `get_n_closest_peers(target, 1)`, C nearest, then A, then B; the routing table holds A and B. Path 0
   sends to A, path 1 to B, and each path also waits for the other's peer. A names C (to path 0), and path 0
   sends to C. Path 1 finishes, since A, the closest peer it knows, has answered. B's answer is then taken by path 0, but `on_success`
   returns `false`.

The tests assert the correct behaviour: lookup 1 has ended once all six requests are answered, and its result
has P3; lookup 2 counts 3 successes for its 3 answered requests. Both fail on master 7105dc9 (output below)
and pass with the patch below.

To run them, append the module to `protocols/kad/src/behaviour/test.rs` and run
`cargo test -p libp2p-kad --lib repro_ -- --nocapture`. On master the first test takes 10 s.

<details><summary>Test module</summary>

```rust
/// An answer that arrives after its path has finished, in the disjoint-path iterator, driven
/// through the behaviour. Each test asserts the correct behaviour, so it fails on master and
/// passes with the fix.
mod repro_disjoint_paths {
    use super::*;

    /// `n` random peers, nearest to `target` first.
    fn peers_by_distance(target: &PeerId, n: usize) -> Vec<PeerId> {
        let t = kbucket::Key::from(*target);
        let mut peers: Vec<PeerId> = (0..n).map(|_| PeerId::random()).collect();
        peers.sort_unstable_by_key(|p| t.distance(&kbucket::Key::from(*p)));
        peers
    }

    /// Disjoint paths with parallelism 2 (two paths, two requests in flight per path), no
    /// background queries. The routing table holds `seeds`; the node is connected to every peer
    /// in `peers`, so each request is handed to a handler at once instead of waiting for a dial.
    fn node(seeds: &[PeerId], peers: &[PeerId]) -> Behaviour<MemoryStore> {
        let local = PeerId::random();
        let mut cfg = Config::new(PROTOCOL_NAME);
        cfg.disjoint_query_paths(true)
            .set_parallelism(NonZeroUsize::new(2).unwrap())
            .set_replication_interval(None)
            .set_publication_interval(None)
            .set_provider_publication_interval(None)
            .set_periodic_bootstrap_interval(None)
            .set_automatic_bootstrap_throttle(None);
        let mut node = Behaviour::with_config(local, MemoryStore::new(local), cfg);
        for (i, p) in peers.iter().enumerate() {
            let address: Multiaddr = format!("/memory/{}", 7000 + i).parse().unwrap();
            if seeds.contains(p) {
                node.add_address(p, address.clone());
            }
            node.on_swarm_event(FromSwarm::ConnectionEstablished(ConnectionEstablished {
                peer_id: *p,
                connection_id: ConnectionId::new_unchecked(i),
                endpoint: &ConnectedPoint::Dialer {
                    address,
                    role_override: Endpoint::Dialer,
                    port_use: PortUse::Reuse,
                },
                failed_addresses: &[],
                other_established: 0,
            }));
        }
        node
    }

    /// The end of a lookup: its statistics and the peers it found.
    type End = (QueryStats, Vec<PeerId>);

    /// Polls the behaviour until it is idle. Returns the peers it sent a FIND_NODE request to and
    /// the end of the lookup, if it ended.
    fn drain(node: &mut Behaviour<MemoryStore>, id: QueryId) -> (Vec<PeerId>, Option<End>) {
        let mut cx = Context::from_waker(Waker::noop());
        let (mut sent, mut ended) = (Vec::new(), None);
        for _ in 0..64 {
            match NetworkBehaviour::poll(node, &mut cx) {
                Poll::Ready(ToSwarm::NotifyHandler {
                    peer_id,
                    event: HandlerIn::FindNodeReq { query_id, .. },
                    ..
                }) if query_id == id => sent.push(peer_id),
                Poll::Ready(ToSwarm::GenerateEvent(Event::OutboundQueryProgressed {
                    id: qid,
                    result: QueryResult::GetClosestPeers(Ok(ok)),
                    stats,
                    step,
                })) if qid == id && step.last => {
                    ended = Some((stats, ok.peers.into_iter().map(|p| p.peer_id).collect()))
                }
                Poll::Ready(_) => {}
                Poll::Pending => return (sent, ended),
            }
        }
        panic!("the behaviour did not reach idle");
    }

    /// `source` answers its FIND_NODE request, naming `closer`.
    fn reply(node: &mut Behaviour<MemoryStore>, id: QueryId, source: PeerId, closer: &[PeerId]) {
        let closer_peers = closer
            .iter()
            .map(|p| KadPeer {
                node_id: *p,
                multiaddrs: Vec::new(),
                connection_ty: ConnectionType::Connected,
            })
            .collect();
        NetworkBehaviour::on_connection_handler_event(
            node,
            source,
            ConnectionId::new_unchecked(0),
            HandlerEvent::FindNodeRes {
                closer_peers,
                query_id: id,
            },
        );
    }

    /// A lookup for the 2 closest peers; P1 is nearest to the target, P6 farthest; the routing
    /// table holds P5 and P6. Path 0 sends to P5, path 1 to P6. P5 names P1, P2, P3 (to path 0
    /// only), P6 names P4 (to path 1 only). Path 0 sends to P1, P2 and P3 and finishes once P1 and
    /// P2 have answered, with its request to P3 still out. P3's answer then reaches no path and is
    /// recorded nowhere. P4 names P3 to path 1, which reaches P3. All six requests have been
    /// answered, so the lookup must end, and P3, which answered, must be in its result. On master
    /// path 1 waits for P3's answer again, and the lookup ends only when path 1's per-peer timeout
    /// (10 s) expires, without P3; the test then takes 10 s.
    #[test]
    fn repro_lookup_ends_when_every_request_is_answered() {
        let target = PeerId::random();
        let p = peers_by_distance(&target, 6);
        let (p1, p2, p3, p4, p5, p6) = (p[0], p[1], p[2], p[3], p[4], p[5]);
        let mut node = node(&[p5, p6], &p);
        let id = node.get_n_closest_peers(target, NonZeroUsize::new(2).unwrap());

        // Each step: the answer delivered, then the requests the behaviour sends next.
        assert_eq!(drain(&mut node, id).0, [p5, p6]);
        let steps: [(PeerId, &[PeerId], &[PeerId]); 6] = [
            (p5, &[p1, p2, p3], &[p1]),
            (p6, &[p4], &[p2, p4]),
            (p1, &[], &[p3]),
            (p2, &[], &[]),   // path 0 has finished; its request to P3 is still out
            (p3, &[], &[]),   // no path takes this answer
            (p4, &[p3], &[]), // path 1 reaches P3 and waits for it
        ];
        let mut ended = None;
        for (source, closer, expected) in steps {
            reply(&mut node, id, source, closer);
            let (mut sent, end) = drain(&mut node, id);
            sent.sort_unstable_by_key(|x| p.iter().position(|y| y == x));
            assert_eq!(sent, expected);
            ended = end;
        }
        let names = |found: &[PeerId]| -> Vec<String> {
            let index = |x: &PeerId| p.iter().position(|y| y == x).unwrap() + 1;
            found.iter().map(|x| format!("P{}", index(x))).collect()
        };

        let result = ended.map(|(_, found)| names(&found));
        println!("observed: 6 FIND_NODE requests, all 6 answered; lookup ended with {result:?}");
        if result.is_none() {
            std::thread::sleep(Duration::from_secs(10));
            let found = drain(&mut node, id).1.expect("the lookup ended").1;
            println!(
                "observed: 10 s later the lookup ends with {:?}",
                names(&found)
            );
        }
        let result = result.expect("every request is answered, so the lookup has ended");
        assert!(
            result.contains(&"P3".to_string()),
            "P3 answered and is among the closest peers"
        );
    }

    /// A lookup for the closest peer; C is nearest, then A, then B; the routing table holds A and
    /// B. Path 0 sends to A, path 1 to B, and each path also waits for the other's peer. A names C
    /// to path 0, which sends to C. Path 1 finishes, since A, the closest peer it knows, has
    /// answered. B's answer is then taken by path 0, so the lookup must count 3 successes for its
    /// 3 answered requests. On master the callback reports B's answer as not taken, and the lookup
    /// counts 2.
    #[test]
    fn repro_answer_taken_by_another_path_is_counted() {
        let target = PeerId::random();
        let p = peers_by_distance(&target, 3);
        let (c, a, b) = (p[0], p[1], p[2]);
        let mut node = node(&[a, b], &p);
        let id = node.get_n_closest_peers(target, NonZeroUsize::new(1).unwrap());

        assert_eq!(drain(&mut node, id).0, [a, b]);
        reply(&mut node, id, a, &[c]);
        assert_eq!(drain(&mut node, id).0, [c]);
        reply(&mut node, id, b, &[]);
        assert!(drain(&mut node, id).1.is_none());
        reply(&mut node, id, c, &[]);
        let stats = drain(&mut node, id).1.expect("the lookup ended").0;

        println!(
            "observed: requests {}, answered 3, successes counted {}, failures {}",
            stats.num_requests(),
            stats.num_successes(),
            stats.num_failures()
        );
        assert_eq!(
            (
                stats.num_requests(),
                stats.num_successes(),
                stats.num_failures()
            ),
            (3, 3, 0),
            "(requests, successes, failures)"
        );
    }
}
```

</details>

**Impact.** It needs `Config::disjoint_query_paths(true)`; the default configuration is not affected. No
dishonest peer is involved, only timing: a path finishes once its `num_results` closest known peers have
answered, which can leave its requests to farther peers outstanding. A path that later reaches such a peer
waits until its per-peer timeout expires (10 s by default, `closest.rs` lines 86 and 321–328) or until the
connection to that peer closes (the behaviour then reports a failure to every query, `behaviour.rs` lines
2158–2161; the swarm's default idle-connection timeout is also 10 s). The lookup ends that much later, and its
result can lack the peer whose answer was lost (test 1). `QueryStats::num_successes()` and `num_failures()`
under-count outcomes taken by a path other than the sender (test 2). There is no crash, and no record is
affected.

To see how often this happens, we ran the example below: 30 nodes on the in-memory transport, each knowing
its two ring neighbours, disjoint paths on, periodic bootstrap off and otherwise default settings, 60
`get_closest_peers` lookups of random keys per run, one at a time.

| Build | Date | Runs | Lookups that took 10 s or more |
|---|---|---|---|
| master 7105dc9 | 2026-12-16 | 10 | 11 of 600 (in 4 runs) |
| master 7105dc9 with the patch | 2026-12-16 | 10 | 0 of 600 |
| master c449090 | 2026-10 | 30 | 24 of 1800 (6, 11 and 7 per 600; in 15 runs) |
| master c449090 with the patch | 2026-10 | 30 | 0 of 1800 |

We did not measure it on a public network, where disjoint paths are not the default.

<details><summary>Example (<code>protocols/kad/examples/disjoint_lookups.rs</code>)</summary>

```rust
//! 30 nodes on the in-memory transport, each knowing its two ring neighbours, with disjoint
//! paths, no periodic bootstrap and otherwise default settings. Each run makes 60 lookups of
//! random keys, one at a time, round-robin over the nodes, and counts the lookups that take 10 s
//! or more.
use std::time::{Duration, Instant};

use libp2p_identity::PeerId;
use libp2p_kad::{Behaviour, Config, Event, Mode, PROTOCOL_NAME, store::MemoryStore};
use libp2p_swarm::{Swarm, SwarmEvent};
use libp2p_swarm_test::SwarmExt;

#[tokio::main]
async fn main() {
    let runs: usize = std::env::args().nth(1).map_or(10, |v| v.parse().unwrap());
    let mut slow = 0;
    for run in 0..runs {
        let mut swarms = Vec::new();
        let mut addrs = Vec::new();
        for _ in 0..30 {
            let mut swarm = Swarm::new_ephemeral_tokio(|key| {
                let id = key.public().to_peer_id();
                let mut cfg = Config::new(PROTOCOL_NAME);
                cfg.set_periodic_bootstrap_interval(None);
                cfg.disjoint_query_paths(true);
                Behaviour::with_config(id, MemoryStore::new(id), cfg)
            });
            let (addr, _) = swarm.listen().with_memory_addr_external().await;
            swarm.behaviour_mut().set_mode(Some(Mode::Server));
            addrs.push(addr);
            swarms.push(swarm);
        }
        let ids: Vec<PeerId> = swarms.iter().map(|s| *s.local_peer_id()).collect();
        for i in 0..30 {
            for j in [(i + 1) % 30, (i + 29) % 30] {
                swarms[i].behaviour_mut().add_address(&ids[j], addrs[j].clone());
            }
        }
        let mut slow_in_run = 0;
        for q in 0..60 {
            let who = q % 30;
            let start = Instant::now();
            let qid = swarms[who].behaviour_mut().get_closest_peers(PeerId::random());
            // Drive all swarms until the lookup ends, for at most 20 s.
            while start.elapsed() < Duration::from_secs(20) {
                let polls = swarms
                    .iter_mut()
                    .enumerate()
                    .map(|(i, s)| Box::pin(async move { (i, s.next_swarm_event().await) }));
                let ((i, event), _, _) = futures::future::select_all(polls).await;
                if i == who
                    && matches!(event, SwarmEvent::Behaviour(Event::OutboundQueryProgressed { id, step, .. })
                        if id == qid && step.last)
                {
                    break;
                }
            }
            if start.elapsed() >= Duration::from_secs(10) {
                slow_in_run += 1;
            }
        }
        slow += slow_in_run;
        println!("run {run}: {slow_in_run} of 60 lookups took 10 s or more");
    }
    println!("total: {slow} of {} lookups took 10 s or more", runs * 60);
}
```

Run it with `cargo run --release -p libp2p-kad --example disjoint_lookups -- 10` (the argument is the number
of runs).

</details>

**Related.**
- In the review of #1473, which added disjoint paths, romanb asked that every assignment to `response` be
  based on asking the iterator identified by `initiated_by`, "to avoid these potential state mismatches"
  ([on `on_failure`](https://github.com/libp2p/rust-libp2p/pull/1473#discussion_r433826552), and
  [later](https://github.com/libp2p/rust-libp2p/pull/1473#discussion_r433863305): "we really need to make sure
  there is never a state mismatch between `response` and the state according to the iterator identified by
  `initiated_by`, which can currently happen"). The `if updated` guard does that, and it is also what drops
  the outcome once that iterator has finished. The patch keeps what the guard protects (a recorded outcome is
  never overwritten) without depending on that iterator.

### Expected behavior

The outcome of a request is recorded when its answer or failure arrives, whether or not the path that sent it
is still running. A path that reaches the peer later takes the recorded outcome at once, and the lookup ends
when every request has been answered. An answer that a path takes is counted in `QueryStats`.

### Actual behavior

An answer that arrives after its path has finished is recorded nowhere. A path that reaches the peer later
waits for it until the per-peer timeout (10 s by default), and the lookup's result lacks that peer. An answer
taken by a path other than the sender's is not counted in `QueryStats`.

### Relevant log output

Master 7105dc9, rustc 1.98.1, `cargo test -p libp2p-kad --lib repro_ -- --nocapture --test-threads 1`:

```
running 2 tests
test behaviour::test::repro_disjoint_paths::repro_answer_taken_by_another_path_is_counted ... observed: requests 3, answered 3, successes counted 2, failures 0
thread 'behaviour::test::repro_disjoint_paths::repro_answer_taken_by_another_path_is_counted' (53548) panicked at protocols/kad/src/behaviour/test.rs:1873:9:
assertion `left == right` failed: (requests, successes, failures)
  left: (3, 2, 0)
 right: (3, 3, 0)
FAILED
test behaviour::test::repro_disjoint_paths::repro_lookup_ends_when_every_request_is_answered ... observed: 6 FIND_NODE requests, all 6 answered; lookup ended with None
observed: 10 s later the lookup ends with ["P1", "P2", "P4", "P5"]
thread 'behaviour::test::repro_disjoint_paths::repro_lookup_ends_when_every_request_is_answered' (53549) panicked at protocols/kad/src/behaviour/test.rs:1838:29:
every request is answered, so the lookup has ended
FAILED
test result: FAILED. 0 passed; 2 failed; 0 ignored; 0 measured; 73 filtered out; finished in 10.01s
```

### Possible Solution

**Fix.**
- Record the outcome whenever the shared entry is still `Waiting`, whether or not the path that sent the
  request takes it (one condition in each callback). A path that reaches the peer later then takes the
  recorded outcome at once in `next`. A recorded outcome is still never overwritten.
- Return `true` when any path took the answer (`updated |=` in the loops over the other paths), as the
  callbacks' documentation says. This changes only `QueryStats`.
- Closer peers still go only to the path that sent the request.
- Recording the outcome only when some other path took the answer would not be enough: in test 1, no path is
  waiting for P3 when its answer arrives.

**Formally verified fix.** We implemented the recording part of the repair in our Verus port. Verus now
proves, without the assumption that stood in for it (that the path that sent a request still waits for it
when the answer arrives), that every answer is recorded and that no unfinished path waits for a peer whose
outcome is recorded. The return-value change is not in our port; test 2 covers it. With the patch on
master 7105dc9, the crate's 73 library tests and the two tests above pass (75 passed): lookup 1 ends as soon
as P4 answers, with P1, P2, P3 and P4, and lookup 2 counts 3 successes:

```
observed: requests 3, answered 3, successes counted 3, failures 0
observed: 6 FIND_NODE requests, all 6 answered; lookup ended with Some(["P1", "P2", "P3", "P4"])
```

<details><summary>Patch against master 7105dc9</summary>

```diff
diff --git a/protocols/kad/src/query/peers/closest/disjoint.rs b/protocols/kad/src/query/peers/closest/disjoint.rs
index 3cf5fa6c..513e8786 100644
--- a/protocols/kad/src/query/peers/closest/disjoint.rs
+++ b/protocols/kad/src/query/peers/closest/disjoint.rs
@@ -115,15 +115,18 @@ impl ClosestDisjointPeersIter {
         {
             updated = self.iters[*initiated_by].on_failure(peer);
 
-            if updated {
+            // Record the outcome even if the iterator that sent the request has
+            // finished and takes nothing: an iterator that yields the peer later
+            // must not wait for a request that is no longer out.
+            if let ResponseState::Waiting = response {
                 *response = ResponseState::Failed;
             }
 
             for (i, iter) in &mut self.iters.iter_mut().enumerate() {
                 if IteratorIndex(i) != *initiated_by {
                     // This iterator never triggered an actual request to the
-                    // given peer - thus ignore the returned boolean.
-                    iter.on_failure(peer);
+                    // given peer, but it may be waiting for the outcome.
+                    updated |= iter.on_failure(peer);
                 }
             }
         }
@@ -163,11 +166,11 @@ impl ClosestDisjointPeersIter {
             // the peer.
             updated = self.iters[*initiated_by].on_success(peer, closer_peers);
 
-            if updated {
-                // Mark the response as succeeded for future iterators yielding
-                // this peer. There is no need to keep the `closer_peers`
-                // around, given that they are only passed to the first
-                // iterator.
+            // Mark the response as succeeded for future iterators yielding
+            // this peer, even if the first iterator has finished and takes
+            // nothing. There is no need to keep the `closer_peers` around,
+            // given that they are only passed to the first iterator.
+            if let ResponseState::Waiting = response {
                 *response = ResponseState::Succeeded;
             }
 
@@ -178,8 +181,8 @@ impl ClosestDisjointPeersIter {
                     // uphold the S/Kademlia disjoint paths guarantee.
                     //
                     // This iterator never triggered an actual request to the
-                    // given peer - thus ignore the returned boolean.
-                    iter.on_success(peer, std::iter::empty());
+                    // given peer, but it may be waiting for the outcome.
+                    updated |= iter.on_success(peer, std::iter::empty());
                 }
             }
         }
```

</details>

### Version

rust-libp2p `master` 7105dc9 (2026-12-11), `libp2p-kad` 0.50.0 (unreleased). The code quoted above is the same
in the released `libp2p-kad` 0.49.0.

### Would you like to work on fixing this bug?

Yes
