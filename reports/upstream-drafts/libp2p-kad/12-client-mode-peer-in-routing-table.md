# kad: a client-mode peer the node dialed enters its routing table when the client opens a Kademlia stream

### Summary

The handler marks the protocol as supported on the first *inbound* Kademlia stream. The behaviour then
puts the peer into the routing table with the address it dialed. A node in client mode opens Kademlia
streams for its own queries, and refuses only incoming ones. So a server-mode node that dials a client
inserts the client into its routing table as soon as the client runs a query through it. The node's
later lookups send the client requests that fail, and the node returns the client to other peers as a
closer peer. With identify, the window is shorter but still there: the client must open its stream
before its identify information arrives, and the entry then stays in the table, marked disconnected.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying
rust-libp2p's Kademlia behaviour against a model of the libp2p Kademlia DHT specification and the
Kademlia paper with [Verus](https://github.com/verus-lang/verus). The verifier could not prove, for the
`ProtocolConfirmed` arm of `on_connection_handler_event`, that a peer this arm inserts into the routing
table runs in server mode. The specification's routing table admits only server-mode nodes. The cause
lies outside the code we verify, in the connection handler: our proof takes its events as given.
Reading the handler for the missing assumption showed that an inbound stream confirms the protocol. The
tests below reproduce the behaviour on master.

**Verified version.** The verified port of libp2p-kad and its proof are public in [ReFlex](https://github.com/reflex-prover/reflex): [`src/ports/kad`](https://github.com/reflex-prover/reflex/tree/main/src/ports/kad), with a [summary of what is proved and what is trusted](https://github.com/reflex-prover/reflex/blob/main/docs/ghost-log/libp2p/verification-summary.md) and [the record of the verified fixes](https://github.com/reflex-prover/reflex/blob/main/docs/ghost-log/libp2p/fixes.md). The method is described in [the paper](https://arxiv.org/abs/2612.17672).

**LLM disclosure:** LLM tools helped us write the proof annotations, the tests and this text. The
finding comes from the verification.

**Where.** `protocols/kad/src/handler.rs`, `on_fully_negotiated_inbound` (lines 511–519 on master
7105dc9; the same in libp2p-kad 0.49.0):

```rust
if self.protocol_status.is_none() {
    // Upon the first successfully negotiated substream, we know that the
    // remote is configured with the same protocol name and we want
    // the behaviour to add this peer to the routing table, if possible.
    self.protocol_status = Some(ProtocolStatus {
        supported: true,
        reported: false,
    });
}
```

`poll` reports this status as `ProtocolConfirmed` with the connection's endpoint. In
`protocols/kad/src/behaviour.rs`, `on_connection_handler_event` (lines 2289–2300), the event
inserts the peer with the dialed address:

```rust
HandlerEvent::ProtocolConfirmed { endpoint } => {
    // [...]
    let address = match endpoint {
        ConnectedPoint::Dialer { address, .. } => Some(address),
        ConnectedPoint::Listener { .. } => None,
    };

    self.connection_updated(source, address, NodeStatus::Connected);
}
```

The comment's premise holds: a client speaks the same protocol. But the libp2p Kademlia DHT
specification ("Client and server mode") tells the two modes apart by what a node accepts, not by what
it opens. It says: "Nodes, both those operating in client and server mode, add another node to their
routing table if and only if that node operates in server mode", and "Nodes operating in client mode do
not advertise support for the libp2p Kademlia protocol identifier. In addition they do not offer the
Kademlia protocol identifier for incoming streams."

**Scenario.**
1. X runs in server mode and C in client mode. X dials C (C is reachable but set to client mode, or another
   protocol opened the connection).
2. C runs a lookup of its own through X, which opens a Kademlia stream to X on that connection.
3. X's handler takes the inbound stream as proof that C supports the protocol and reports
   `ProtocolConfirmed`. X inserts C into its routing table with the address it dialed.
4. X's later lookups send C requests, which C refuses, and X names C to other peers as a closer peer.
5. With identify, step 3 happens only if C's stream reaches X before C's identify information. When that
   information arrives, X marks C disconnected but keeps the entry.

**Reproduction.** Two in-memory swarms. X is in server mode and C in client mode; X dials C. C adds X's
address and runs one `get_closest_peers` lookup, which opens a Kademlia stream to X. Then X runs a
lookup of its own.
- Without identify, X inserts C as connected. X's next lookup sends C a request, which fails, and the
  lookup returns no peers.
- With identify on both nodes, X learns from C's identify information that C does not support the
  protocol. Once it has, an inbound stream changes nothing, because the status is already set. The
  outcome therefore depends on which reaches X first: C's Kademlia stream or C's identify information.
  - If C issues its lookup in the same scheduler turn in which the connection is established, C wins in
    15 of 15 runs. When identify then arrives, the handler reports `ProtocolNotSupported`. That event's
    doc comment says the peer "should be removed from the routing table" (handler.rs:190–191), but the
    behaviour only marks it disconnected (behaviour.rs:2303–2309). C stays in X's table, and X's next
    lookup still fails at C.
  - If C waits 500 ms, C is never inserted (0 of 15 runs).
  - In one variant of the test, a single zero-length timer between the connection and the lookup was
    enough for identify to win every run (seen on master c449090 in October; not re-run on 7105dc9).
  - The in-memory transport has no latency, so it does not tell how wide the window is on a real
    network. There, X learns C's protocols one round trip after the connection (X asks, C answers),
    while C's stream reaches X after about half a round trip. We have not measured this.

The tests assert the correct behaviour: X emits no `RoutingUpdated` for C, C is not in X's table, and X's
next lookup sends C no request. Both fail on master 7105dc9 (output below) and pass with the patch below. The
500 ms case is a control.

To run it, save the file as `protocols/kad/tests/client_mode_dialed.rs` and run
`cargo test -p libp2p-kad --test client_mode_dialed -- --nocapture`.

<details><summary>Test (protocols/kad/tests/client_mode_dialed.rs)</summary>

```rust
// A server-mode node X dials C, a node in client mode. C then runs one lookup through X. C must
// stay out of X's routing table. The tests assert the correct behaviour, so they fail on master.
use std::time::Duration;

use libp2p_identify as identify;
use libp2p_identity::{Keypair, PeerId};
use libp2p_kad::{Behaviour, Config, Event, Mode, PROTOCOL_NAME, QueryResult, store::MemoryStore};
use libp2p_swarm::{Swarm, SwarmEvent, behaviour::toggle::Toggle};
use libp2p_swarm_test::SwarmExt;

#[derive(libp2p_swarm::NetworkBehaviour)]
#[behaviour(prelude = "libp2p_swarm::derive_prelude")]
struct Node {
    identify: Toggle<identify::Behaviour>,
    kad: Behaviour<MemoryStore>,
}

fn node(k: Keypair, with_identify: bool) -> Node {
    let id = k.public().to_peer_id();
    let identify = with_identify
        .then(|| identify::Behaviour::new(identify::Config::new("/t/1".into(), k.public())));
    Node {
        identify: Toggle::from(identify),
        kad: Behaviour::with_config(id, MemoryStore::new(id), Config::new(PROTOCOL_NAME)),
    }
}

struct Seen {
    inserted: bool,         // X emitted `RoutingUpdated` for C
    status: Option<String>, // C's status in X's routing table afterwards
    peers: usize,           // peers returned by X's own next lookup
    failures: u32,          // failed requests of that lookup
}

/// Drives both swarms for `ms` milliseconds; notes whether X emits `RoutingUpdated` for `cid`.
async fn drive(x: &mut Swarm<Node>, c: &mut Swarm<Node>, ms: u64, cid: PeerId, seen: &mut bool) {
    let deadline = tokio::time::sleep(Duration::from_millis(ms));
    tokio::pin!(deadline);
    loop {
        tokio::select! {
            _ = &mut deadline => return,
            ev = x.next_swarm_event() => {
                if let SwarmEvent::Behaviour(NodeEvent::Kad(Event::RoutingUpdated { peer, .. })) = ev {
                    *seen |= peer == cid;
                }
            }
            _ = c.next_swarm_event() => {}
        }
    }
}

/// X dials C. C looks up a random key through X, in the same scheduler turn as the connection
/// (`delay_ms == 0`) or after `delay_ms`. Then X runs a lookup of its own.
async fn run(with_identify: bool, delay_ms: u64) -> Seen {
    let mut x = Swarm::new_ephemeral_tokio(|k| node(k, with_identify));
    let mut c = Swarm::new_ephemeral_tokio(|k| node(k, with_identify));
    let (xaddr, _) = x.listen().with_memory_addr_external().await;
    c.listen().with_memory_addr_external().await;
    x.behaviour_mut().kad.set_mode(Some(Mode::Server));
    c.behaviour_mut().kad.set_mode(Some(Mode::Client));
    let (xid, cid) = (*x.local_peer_id(), *c.local_peer_id());
    x.connect(&mut c).await; // X dials C

    let mut inserted = false;
    if delay_ms > 0 {
        drive(&mut x, &mut c, delay_ms, cid, &mut inserted).await;
    }
    c.behaviour_mut().kad.add_address(&xid, xaddr);
    c.behaviour_mut().kad.get_closest_peers(PeerId::random()); // C opens a Kademlia stream to X
    drive(&mut x, &mut c, 1000, cid, &mut inserted).await;

    let mut status = None;
    for bucket in x.behaviour_mut().kad.kbuckets() {
        for e in bucket.iter() {
            if e.node.key.preimage() == &cid {
                status = Some(format!("{:?}", e.status));
            }
        }
    }

    let qid = x.behaviour_mut().kad.get_closest_peers(PeerId::random());
    loop {
        tokio::select! {
            ev = x.next_swarm_event() => {
                if let SwarmEvent::Behaviour(NodeEvent::Kad(Event::OutboundQueryProgressed {
                    id, result: QueryResult::GetClosestPeers(r), stats, step,
                })) = ev {
                    if id == qid && step.last {
                        let peers = r.map(|ok| ok.peers.len()).unwrap_or(0);
                        return Seen { inserted, status, peers, failures: stats.num_failures() };
                    }
                }
            }
            _ = c.next_swarm_event() => {}
        }
    }
}

#[tokio::test]
async fn dialed_client_stays_out_of_routing_table() {
    let s = tokio::time::timeout(Duration::from_secs(30), run(false, 0)).await.unwrap();
    println!(
        "without identify: RoutingUpdated for C = {}, C in X's table = {:?}; \
         X's next lookup: {} peers, {} failed request(s)",
        s.inserted, s.status, s.peers, s.failures
    );
    assert!(
        !s.inserted && s.status.is_none(),
        "a client-mode peer is in the routing table"
    );
    assert_eq!(s.failures, 0, "X's lookup sent the client a request");
}

#[tokio::test]
async fn dialed_client_stays_out_of_routing_table_with_identify() {
    let mut inserted = [0; 2];
    let mut failed_at_c = [0; 2];
    let mut statuses = [Vec::new(), Vec::new()];
    for (i, delay_ms) in [0, 500].into_iter().enumerate() {
        for _ in 0..15 {
            let s = tokio::time::timeout(Duration::from_secs(30), run(true, delay_ms))
                .await
                .unwrap();
            inserted[i] += s.inserted as usize;
            failed_at_c[i] += (s.failures == 1) as usize;
            if !statuses[i].contains(&s.status) {
                statuses[i].push(s.status);
            }
        }
        let when = if delay_ms == 0 { "at once".to_string() } else { format!("after {delay_ms} ms") };
        println!(
            "with identify, C looks up {when}: RoutingUpdated for C in {}/15 runs, \
             C in X's table afterwards: {:?}, X's next lookup failed at C in {}/15 runs",
            inserted[i], statuses[i], failed_at_c[i]
        );
    }
    assert_eq!(inserted[1], 0, "control: C is not inserted once identify has run");
    assert_eq!(
        inserted[0], 0,
        "a client-mode peer that looked up at once is in the routing table"
    );
}
```

</details>

**Impact.**
- **Trigger:** a peer in client mode that the node dialed, and that opens a Kademlia stream on that
  connection. Without identify, any such stream triggers it; with identify, only a stream that arrives
  before the peer's identify information. No misbehaviour is needed.
- **When a server dials a client:** this is not the usual direction, because clients are usually not
  reachable. It happens, for example, with a reachable node that is set to client mode, or with a
  connection that another protocol opened.
- **Effect:** the client sits in the routing table. Without identify it is marked connected; it becomes
  disconnected when the connection closes (`on_connection_closed`, behaviour.rs:2162). With identify it
  is marked disconnected as soon as the client's identify information arrives.
  - Failed requests do not remove it. A disconnected entry is replaced only when a new peer waits for
    room in a full bucket.
  - Until then, the node's lookups send it requests that fail.
  - The node returns it in its replies to FIND_NODE, GET_VALUE and GET_PROVIDERS, and those replies do
    not filter by status (`find_closest_local_peers`, behaviour.rs:781–791).
- **What does not happen:** no crash and no data loss. A dishonest peer gains nothing from this that it
  could not get by running in server mode.
- **Frequency:** we have not measured this on the public network.

**Related.**
- [#1821](https://github.com/libp2p/rust-libp2p/pull/1821) (2020) added the confirmation on the first
  inbound or outbound stream, to keep out peers with another protocol name. This was before client mode
  existed.
- In the review of [#3877](https://github.com/libp2p/rust-libp2p/pull/3877), which added client mode,
  mxinden made the same point:
  ["The only thing that matters to `libp2p-kad` is whether the remote node is a server or not. Thus I
  don't think there is any value in switching from `ProtocolStatus::Unknown` to `ProtocolStatus::Cofirmed`
  in `on_fully_negotiated_inbound`."](https://github.com/libp2p/rust-libp2p/pull/3877#discussion_r1188050691)
  The thread has no reply, and the code was kept.
- Open PR [#6649](https://github.com/libp2p/rust-libp2p/pull/6649) fixes a different bug in the same
  status machine: `compute_new_protocol_status` drops an unreported confirmation. The two changes touch
  different functions, and #6649 applies on top of the patch below (checked on master 7105dc9 with the
  PR's source and test changes of 2026-12-16, without its changelog and version bump). With both applied,
  these all pass: #6649's new test `tests/protocol_confirmation.rs`, `tests/client_mode.rs`, the two tests
  above, and the library tests (74, counting #6649's new unit test). After both changes, identify's report
  is the only way a peer gets confirmed without an outbound stream, so #6649 matters more.

### Expected behavior

A peer in client mode is not inserted into the routing table: the libp2p Kademlia DHT specification admits a
node "if and only if that node operates in server mode". An inbound Kademlia stream from a peer does not show
that the peer accepts Kademlia streams itself.

### Actual behavior

A server-mode node that dialed a client-mode peer inserts it as soon as the client opens a Kademlia stream on
that connection. Without identify the entry is marked connected; with identify, if the stream arrives before
the client's identify information, the entry is inserted and then kept as disconnected. The node's lookups
send the client requests that fail.

### Relevant log output

Master 7105dc9, rustc 1.98.1, `cargo test -p libp2p-kad --test client_mode_dialed -- --nocapture --test-threads 1`:

```
running 2 tests
test dialed_client_stays_out_of_routing_table ... without identify: RoutingUpdated for C = true, C in X's table = Some("Connected"); X's next lookup: 0 peers, 1 failed request(s)
thread 'dialed_client_stays_out_of_routing_table' (82901) panicked at protocols/kad/tests/client_mode_dialed.rs:108:5:
a client-mode peer is in the routing table
FAILED
test dialed_client_stays_out_of_routing_table_with_identify ... with identify, C looks up at once: RoutingUpdated for C in 15/15 runs, C in X's table afterwards: [Some("Disconnected")], X's next lookup failed at C in 15/15 runs
with identify, C looks up after 500 ms: RoutingUpdated for C in 0/15 runs, C in X's table afterwards: [None], X's next lookup failed at C in 0/15 runs
thread 'dialed_client_stays_out_of_routing_table_with_identify' (82904) panicked at protocols/kad/tests/client_mode_dialed.rs:139:5:
assertion `left == right` failed: a client-mode peer that looked up at once is in the routing table
  left: 15
 right: 0
FAILED
test result: FAILED. 0 passed; 2 failed; 0 ignored; 0 measured; 0 filtered out; finished in 38.73s
```

### Possible Solution

**Fix (outside the verified code).**
- The patch removes the block in `on_fully_negotiated_inbound` that marks the protocol as supported.
- The protocol is still confirmed in two ways, and a client-mode peer does neither:
  - when the remote accepts a stream the node opened (`on_fully_negotiated_outbound`,
    handler.rs:487–494);
  - when the remote advertises the protocol (`RemoteProtocolsChange`, handler.rs:799–813).
- The cost falls on nodes without identify. A peer that only opens streams to the node no longer
  produces `ProtocolConfirmed`, so:
  - a server-mode peer the node dialed is inserted only once the node opens a Kademlia stream to it;
  - a peer that dialed the node no longer causes `Event::UnroutablePeer`;
  - an existing entry is no longer set back to connected when the peer reconnects to the node and only
    sends requests.
- With identify, servers are confirmed by their protocols as before. Upstream's
  `tests/client_mode.rs`, which uses identify, passes unchanged.
- The handler is outside the code we verify, so no proof changes. In our Verus port, the assumption the
  verifier needed at this arm is that a peer which confirms the protocol on a connection the node dialed
  runs in server mode. That assumption is still trusted, but with the patch it is true of the handler,
  and of any peer that follows the specification.
- With the patch on master 7105dc9, the crate's 73 library tests, `tests/client_mode.rs` (4 tests) and the
  two tests above pass: X emits no `RoutingUpdated` for C, C stays out of X's table, and X's next lookup
  sends no request to C:

```
without identify: RoutingUpdated for C = false, C in X's table = None; X's next lookup: 0 peers, 0 failed request(s)
with identify, C looks up at once: RoutingUpdated for C in 0/15 runs, C in X's table afterwards: [None], X's next lookup failed at C in 0/15 runs
with identify, C looks up after 500 ms: RoutingUpdated for C in 0/15 runs, C in X's table afterwards: [None], X's next lookup failed at C in 0/15 runs
```

<details><summary>Patch against master 7105dc9</summary>

```diff
diff --git a/protocols/kad/src/handler.rs b/protocols/kad/src/handler.rs
index 53d82de3a..3547ff9b1 100644
--- a/protocols/kad/src/handler.rs
+++ b/protocols/kad/src/handler.rs
@@ -508,15 +508,13 @@ impl Handler {
             future::Either::Right(p) => match p {},
         };
 
-        if self.protocol_status.is_none() {
-            // Upon the first successfully negotiated substream, we know that the
-            // remote is configured with the same protocol name and we want
-            // the behaviour to add this peer to the routing table, if possible.
-            self.protocol_status = Some(ProtocolStatus {
-                supported: true,
-                reported: false,
-            });
-        }
+        // An inbound substream shows that the remote speaks our protocol, not
+        // that it accepts requests: a node in client mode opens Kademlia
+        // substreams for its own queries but accepts none. The protocol is
+        // confirmed by an outbound substream the remote accepted
+        // (`on_fully_negotiated_outbound`) or by the protocols it advertises
+        // (`RemoteProtocolsChange`); a node in client mode does neither.
+        // Confirming it here put a dialed client-mode peer into the routing table.
 
         if self.inbound_substreams.len() == MAX_NUM_STREAMS {
             if let Some(s) = self.inbound_substreams.iter_mut().find(|s| {
```

</details>

### Version

rust-libp2p `master` 7105dc9 (2026-12-11), `libp2p-kad` 0.50.0 (unreleased). The code quoted above is the same
in the released `libp2p-kad` 0.49.0.

### Would you like to work on fixing this bug?

Yes
