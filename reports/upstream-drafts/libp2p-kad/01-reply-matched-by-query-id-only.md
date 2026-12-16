# kad: a reply is matched to its query only by `QueryId`, not checked against the request it answers

### Summary

The connection handler returns each reply with the `QueryId` of the request it was read for, and the behaviour
applies the reply to whatever that query is doing at that moment. Nothing checks that the reply answers the
request. A `GET_VALUE` reply carrying a record for another key is reported to the application as the record
found. A `PUT_VALUE` echo of another record counts toward the publication's quorum, and so does a `PUT_VALUE`
echo sent in answer to the publication's earlier `FIND_NODE` request, by a peer that was never sent the record.
With honest peers only, in a bootstrap, a peer's reply to a request of a lookup that has ended is taken as its
answer for the next lookup, and its reply to the next lookup's own request is then dropped.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying
rust-libp2p's Kademlia behaviour against a model of the libp2p Kademlia DHT specification and the Kademlia paper
with [Verus](https://github.com/verus-lang/verus), and the verifier could not prove, for this code path, that a
reply the behaviour takes answers a request the query's current phase has outstanding to that peer, is of that
request's kind, and carries a `GET_VALUE` record for the requested key or a `PUT_VALUE` echo of the record sent.
The tests below reproduce the behaviour on master.

**Verified version.** The verified port of libp2p-kad and its proof are public in [ReFlex](https://github.com/reflex-prover/reflex): [`src/ports/kad`](https://github.com/reflex-prover/reflex/tree/main/src/ports/kad), with a [summary of what is proved and what is trusted](https://github.com/reflex-prover/reflex/blob/main/docs/ghost-log/libp2p/verification-summary.md) and [the record of the verified fixes](https://github.com/reflex-prover/reflex/blob/main/docs/ghost-log/libp2p/fixes.md). The method is described in [the paper](https://arxiv.org/abs/2612.17672).

**LLM disclosure:** LLM tools helped us write the proof annotations, the tests and this text. The finding comes
from the verification.

**Where.** `protocols/kad/src/handler.rs`, `process_kad_response` (lines 1016–1017 on master 7105dc9; the same
in libp2p-kad 0.49.0) turns whatever reply arrived into the `HandlerEvent` of its kind, with the request's
`QueryId`:

```rust
fn process_kad_response(event: KadResponseMsg, query_id: QueryId) -> HandlerEvent {
    // TODO: must check that the response corresponds to the request
```

`protocols/kad/src/behaviour.rs`, `on_connection_handler_event`, then gives each event to the query the id
names, whatever that query asked:

- **A record for another key.** The `GetRecordRes` arm (lines 2461–2510) reports any record the reply carries
  as `GetRecordOk::FoundRecord` (lines 2475–2491) and sets `found_a_record`, so the query also ends with
  `FinishedWithNoAdditionalRecord` instead of `NotFound` (line 1610). `FoundRecord(PeerRecord)` carries the
  sender and the record, not the requested key (lines 2744–2749). go-libp2p-kad-dht rejects such a reply
  ([`ErrIncorrectRecord`](https://github.com/libp2p/go-libp2p-kad-dht/blob/89f024ed30ce694352508eae183b366077eff3b1/pb/protocol_messenger.go#L130-L134)),
  and so does js-libp2p
  (["received record key did not match the requested key"](https://github.com/libp2p/js-libp2p/blob/fab409544d968c90184f515c842755a0e819a372/packages/kad-dht/src/peer-routing/index.ts#L331-L334)).
  The crate documents `get_record` as "Performs a lookup for a record in the DHT". The spec's `GET_VALUE` rule is
  a rule for the responder: "`record` is set to the value for the given key (if found in the datastore)".
- **An echo of another record.** The `PutRecordRes` arm (lines 2516–2525) does not look at the echoed key or
  value, and adds the sender to `success` whether or not the query was waiting for it:

  ```rust
  HandlerEvent::PutRecordRes { query_id, .. } => {
      if let Some(query) = self.queries.get_mut(&query_id) {
          query.on_success(&source, vec![]);
          if let QueryInfo::PutRecord {
              phase: PutRecordPhase::PutRecord { success, .. },
              quorum,
              ..
          } = &mut query.info
          {
              success.push(source);
  ```

  `Query::on_success` ignores a peer the store phase did not send to, but `success.push(source)` (line 2525)
  runs anyway. The spec: the target node "stores it in the datastore and as a response echoes the request".
  go-libp2p-kad-dht
  (["value not put correctly"](https://github.com/libp2p/go-libp2p-kad-dht/blob/89f024ed30ce694352508eae183b366077eff3b1/pb/protocol_messenger.go#L85-L89))
  and js-libp2p
  ([`Value not put correctly`](https://github.com/libp2p/js-libp2p/blob/fab409544d968c90184f515c842755a0e819a372/packages/kad-dht/src/content-fetching/index.ts#L184-L190))
  compare the echoed value with the one sent. The crate's `Quorum` is "the minimum number of distinct nodes
  that must be successfully contacted in order for a query to succeed". This crate's own server echoes the key
  and value; the comment there (lines 1890–1892) calls that "the weird libp2p protocol requirement to send back
  the value in the response, although this is a waste of resources".
- **A reply of another kind.** A `FIND_NODE` reply to a `GET_VALUE` request counts as the request's success, as
  a `GET_VALUE` reply with no record and the same peers would.
- **A reply to an earlier lookup of a bootstrap.** A bootstrap runs one lookup after another under one
  `QueryId`: `query_finished` (lines 1503–1511) and `query_timeout` (lines 1704–1713) continue it with
  `continue_iter_closest(query_id, target, peers, info)`, which inserts a new `Query` under the same id
  (`query.rs`, lines 134–168). The requests of the lookup that ended stay out until their reply arrives or the
  handler times them out. The lookup's iterator takes a result by peer (`query/peers/closest.rs`, line 140:
  "Callback for delivering the result of a successful request to a peer"), so when the next lookup has asked
  the same peer again, the peer's reply to the old request (the closest nodes it knows to the *old* target) is
  taken as its answer for the new target, and its reply to the new request is then ignored as a repeat. The
  spec's lookup ("Peer routing", step 3.1): "If successful the response will contain the `k` closest nodes the
  peer knows to the key `Key`. Add them to the candidate list `Pn`". Its "Bootstrap process" adds:
  "Implementations may diverge from this base algorithm as long as they adhere to the wire format and keep their
  routing table up-to-date". A publication also continues under the same id (its lookup, then its store), but
  its store phase sends only to peers that answered the lookup, so no honest reply is taken across phases there.
- **A dishonest reply across a publication's phases.** A peer whose lookup request is still out when the store
  phase starts can answer that `FIND_NODE` request with a `PUT_VALUE` echo; by line 2525 it counts toward the
  quorum, although the peer was never sent the record.

**Scenario.** Four cases, each with one node and the peers it has a connection to.
1. `get_record(K)` asks R; R answers with a record for K'.
2. `put_record_to(record for K, [R], Quorum::One)`; R echoes K'.
3. Honest peers. A bootstrap's lookup of the local key is ended while its `FIND_NODE` to R is outstanding (the
   test calls `finish()`; a lookup also ends this way when its `k` closest peers have answered, or when it times
   out). The bucket refresh that follows asks R again. R's reply to the first request names X; its reply to the
   refresh's request names Y.
4. A dishonest peer. `put_record`'s lookup is ended (`finish()`) with its `FIND_NODE` to B outstanding; the
   store phase sends `PUT_VALUE` to A only. B answers its `FIND_NODE` request with a `PUT_VALUE` echo of the
   record.

**Reproduction.** Four tests, one per case, drive one `Behaviour` in process and hand each reply back through
`on_connection_handler_event` with the token the behaviour gave the handler for the request, as the handler
does. They observe the events for the application and the peers the behaviour dials. No network is involved.
The tests assert the correct behaviour: all four fail on master 7105dc9 (output below) and pass with the
patch below.

To run them, append the tests to `protocols/kad/src/behaviour/test.rs` and run
`cargo test -p libp2p-kad --lib repro_ -- --nocapture`.

<details><summary>Tests</summary>

```rust
// ---------------------------------------------------------------------------------------------
// A reply is matched to its query only by `QueryId`. Each test asserts the correct behaviour,
// so it fails on master and passes with the fix.
// ---------------------------------------------------------------------------------------------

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

/// A behaviour for `local` that knows `remotes` and has a connection to each of them, so that a
/// request to one of them is handed to its handler at once instead of being parked for a dial.
fn repro_node(local: PeerId, remotes: &[PeerId]) -> Behaviour<MemoryStore> {
    let mut node = Behaviour::with_config(local, MemoryStore::new(local), repro_config());
    for (i, remote) in remotes.iter().enumerate() {
        let address: Multiaddr = format!("/memory/{}", 7000 + i).parse().unwrap();
        node.add_address(remote, address.clone());
        node.on_swarm_event(FromSwarm::ConnectionEstablished(ConnectionEstablished {
            peer_id: *remote,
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

/// What the behaviour produced until it was idle: the events for the application, the requests
/// handed to the handlers (each carries the token the handler returns with the reply), and the
/// peers it dialed.
struct Drained {
    events: Vec<Event>,
    requests: Vec<(PeerId, HandlerIn)>,
    dials: Vec<PeerId>,
}

fn repro_drain(node: &mut Behaviour<MemoryStore>) -> Drained {
    let mut cx = Context::from_waker(Waker::noop());
    let mut out = Drained {
        events: Vec::new(),
        requests: Vec::new(),
        dials: Vec::new(),
    };
    for _ in 0..64 {
        match NetworkBehaviour::poll(node, &mut cx) {
            Poll::Ready(ToSwarm::GenerateEvent(event)) => out.events.push(event),
            Poll::Ready(ToSwarm::NotifyHandler { peer_id, event, .. }) => {
                out.requests.push((peer_id, event))
            }
            Poll::Ready(ToSwarm::Dial { opts }) => out.dials.extend(opts.get_peer_id()),
            Poll::Ready(_) => {}
            Poll::Pending => return out,
        }
    }
    panic!("the behaviour did not reach idle");
}

/// The handler of `peer` returns `event`, as it does for a reply read on a request's stream.
fn repro_reply(node: &mut Behaviour<MemoryStore>, peer: PeerId, event: HandlerEvent) {
    NetworkBehaviour::on_connection_handler_event(
        node,
        peer,
        ConnectionId::new_unchecked(0),
        event,
    );
}

fn repro_peer(peer: PeerId, port: u16) -> KadPeer {
    KadPeer {
        node_id: peer,
        multiaddrs: vec![format!("/memory/{port}").parse().unwrap()],
        connection_ty: ConnectionType::NotConnected,
    }
}

/// `get_record(K)` asks R; R answers with a record for K'. The record must not be reported as
/// the query's `FoundRecord`, and the query must end with `NotFound`.
#[test]
fn repro_record_for_another_key_is_not_reported() {
    let remote = PeerId::random();
    let mut node = repro_node(PeerId::random(), &[remote]);
    let asked = Key::new(&b"asked");
    let other = Key::new(&b"other");
    let id = node.get_record(asked.clone());
    let token = match repro_drain(&mut node).requests.as_slice() {
        [(peer, HandlerIn::GetRecord { query_id, .. })] if peer == &remote => *query_id,
        other => panic!("expected one GET_VALUE request to R, got {other:?}"),
    };

    repro_reply(
        &mut node,
        remote,
        HandlerEvent::GetRecordRes {
            record: Some(Record::new(other.clone(), b"value".to_vec())),
            closer_peers: vec![],
            query_id: token,
        },
    );
    let events = repro_drain(&mut node).events;
    let found = events.iter().find_map(|e| match e {
        Event::OutboundQueryProgressed {
            id: qid,
            result: QueryResult::GetRecord(Ok(GetRecordOk::FoundRecord(r))),
            ..
        } if *qid == id => Some(r.record.key.clone()),
        _ => None,
    });
    let finished_ok = events.iter().find_map(|e| match e {
        Event::OutboundQueryProgressed {
            id: qid,
            result: QueryResult::GetRecord(r),
            step,
            ..
        } if *qid == id && step.last => Some(r.is_ok()),
        _ => None,
    });
    println!(
        "observed: get_record({asked:?}), R replies with a record for {other:?}: FoundRecord with key {found:?}, query ends Ok = {finished_ok:?}"
    );
    assert_eq!(
        (found, finished_ok),
        (None, Some(false)),
        "a record for another key is not the record asked for"
    );
}

/// `put_record_to(record for K, [R], Quorum::One)`; R echoes K'. The echo must not meet the
/// quorum.
#[test]
fn repro_put_echo_of_another_key_does_not_meet_the_quorum() {
    let remote = PeerId::random();
    let mut node = repro_node(PeerId::random(), &[remote]);
    let key = Key::new(&b"put-key");
    let other = Key::new(&b"other-key");
    let value = b"put-value".to_vec();
    let id = node.put_record_to(
        Record::new(key.clone(), value.clone()),
        vec![remote].into_iter(),
        Quorum::One,
    );
    let token = match repro_drain(&mut node).requests.as_slice() {
        [(peer, HandlerIn::PutRecord { query_id, .. })] if peer == &remote => *query_id,
        other => panic!("expected one PUT_VALUE request to R, got {other:?}"),
    };

    repro_reply(
        &mut node,
        remote,
        HandlerEvent::PutRecordRes {
            key: other.clone(),
            value,
            query_id: token,
        },
    );
    let outcome = repro_drain(&mut node).events.iter().find_map(|e| match e {
        Event::OutboundQueryProgressed {
            id: qid,
            result: QueryResult::PutRecord(r),
            step,
            ..
        } if *qid == id && step.last => Some(r.is_ok()),
        _ => None,
    });
    println!(
        "observed: PUT_VALUE of {key:?} to R with Quorum::One, R echoes {other:?}: put Ok = {outcome:?}"
    );
    assert_eq!(
        outcome,
        Some(false),
        "an echo of another record does not acknowledge the record sent"
    );
}

/// Honest peers. The bootstrap's lookup of the local key ends (here: `finish()`) with its
/// FIND_NODE to R outstanding; the bucket refresh that follows asks R again. R's reply to the
/// first request (naming X) must not be taken as its answer for the refresh, and R's reply to
/// the refresh's own request (naming Y) must be: the refresh dials Y, not X.
#[test]
fn repro_reply_of_an_earlier_bootstrap_phase_is_not_taken() {
    let local = PeerId::random();
    let local_key = kbucket::Key::from(local);
    // R below the farthest bucket, so that a bucket refresh follows the lookup of the local key
    // and R is the only peer known for it.
    let remote = std::iter::repeat_with(PeerId::random)
        .find(|p| {
            local_key
                .distance(&kbucket::Key::from(*p))
                .ilog2()
                .is_some_and(|bucket| bucket < 255)
        })
        .unwrap();
    let mut node = repro_node(local, &[remote]);

    let id = node.bootstrap().unwrap();
    let phase1 = match repro_drain(&mut node).requests.as_slice() {
        [(peer, HandlerIn::FindNodeReq { query_id, .. })] if peer == &remote => *query_id,
        other => panic!("expected one FIND_NODE request to R, got {other:?}"),
    };
    node.query_mut(&id).unwrap().finish();
    let phase2 = repro_drain(&mut node)
        .requests
        .iter()
        .find_map(|(peer, req)| match req {
            HandlerIn::FindNodeReq { query_id, .. } if peer == &remote => Some(*query_id),
            _ => None,
        })
        .expect("the bucket refresh asks R");

    let (x, y) = (PeerId::random(), PeerId::random());
    let before = node.query(&id).unwrap().stats().num_successes();
    // R's reply to the lookup of the local key arrives.
    repro_reply(
        &mut node,
        remote,
        HandlerEvent::FindNodeRes {
            closer_peers: vec![repro_peer(x, 9001)],
            query_id: phase1,
        },
    );
    let late = node.query(&id).unwrap().stats().num_successes();
    // R's reply to the bucket refresh arrives.
    repro_reply(
        &mut node,
        remote,
        HandlerEvent::FindNodeRes {
            closer_peers: vec![repro_peer(y, 9002)],
            query_id: phase2,
        },
    );
    let own = node.query(&id).unwrap().stats().num_successes();
    let dials = repro_drain(&mut node).dials;
    let (x_dialed, y_dialed) = (dials.contains(&x), dials.contains(&y));
    println!(
        "observed: refresh successes {before} -> {late} (reply to the earlier phase) -> {own} (reply to its own request); dialed X {x_dialed}, Y {y_dialed}"
    );
    assert_eq!(
        (before, late, own, x_dialed, y_dialed),
        (0, 0, 1, false, true),
        "the refresh takes R's reply to its own request, not the reply to the earlier lookup"
    );
}

/// A dishonest peer. `put_record`'s lookup ends (here: `finish()`) with its FIND_NODE to B
/// outstanding; the store phase sends PUT_VALUE to A only. B answers its FIND_NODE request with a
/// PUT_VALUE echo of the record: the put must not succeed on B's echo, since B was never sent the
/// record and A has not answered.
#[test]
fn repro_put_quorum_not_met_by_a_peer_never_sent_the_record() {
    let (a, b) = (PeerId::random(), PeerId::random());
    let mut node = repro_node(PeerId::random(), &[a, b]);
    let key = Key::new(&b"put-key");
    let value = b"put-value".to_vec();
    let id = node
        .put_record(Record::new(key.clone(), value.clone()), Quorum::One)
        .unwrap();
    let requests = repro_drain(&mut node).requests;
    let lookup_token = |p: PeerId| {
        requests
            .iter()
            .find_map(|(peer, req)| match req {
                HandlerIn::FindNodeReq { query_id, .. } if *peer == p => Some(*query_id),
                _ => None,
            })
            .expect("the lookup asks A and B")
    };
    let (token_a, token_b) = (lookup_token(a), lookup_token(b));
    repro_reply(
        &mut node,
        a,
        HandlerEvent::FindNodeRes {
            closer_peers: vec![],
            query_id: token_a,
        },
    );
    node.query_mut(&id).unwrap().finish();
    let stored_at: Vec<PeerId> = repro_drain(&mut node)
        .requests
        .iter()
        .filter(|(_, req)| matches!(req, HandlerIn::PutRecord { .. }))
        .map(|(peer, _)| *peer)
        .collect();
    assert_eq!(
        stored_at,
        vec![a],
        "the store phase sends PUT_VALUE to A only"
    );

    // B answers its FIND_NODE request with a PUT_VALUE echo.
    repro_reply(
        &mut node,
        b,
        HandlerEvent::PutRecordRes {
            key: key.clone(),
            value,
            query_id: token_b,
        },
    );
    let outcome = repro_drain(&mut node).events.iter().find_map(|e| match e {
        Event::OutboundQueryProgressed {
            id: qid,
            result: QueryResult::PutRecord(r),
            step,
            ..
        } if *qid == id && step.last => Some(r.is_ok()),
        _ => None,
    });
    println!(
        "observed: PUT_VALUE sent to A only; B answers its FIND_NODE request with a PUT_VALUE echo: put Ok = {outcome:?}"
    );
    assert_ne!(
        outcome,
        Some(true),
        "a peer that was never sent the record does not count toward the quorum"
    );
}
```

</details>

**Impact.**
- Cases 1, 2 and 4 need a dishonest or broken peer that a query contacts; the default configuration is
  affected. With such a peer, `get_record(K)` reports a record of another key as its result and ends as found.
  The event does not carry the requested key, so an application notices only if it compares `record.key` with
  the key it asked for. Record values are not authenticated by the crate, and a dishonest peer can already
  return a false value for K; what changes is that a genuine record of another key, for example a correctly
  signed one that passes a validator keyed on `record.key`, is attributed to K. The documentation of
  `cache_candidates` suggests writing a selected record back with `put_record_to`, which would store K' at the
  peers closest to K. A put is reported successful on an acknowledgement that does not acknowledge the record
  (2), or that comes from a peer it never sent the record to (4). A dishonest peer that was sent the record can
  echo it without storing it, so the echo check mainly catches broken peers.
- Case 3 needs no misbehaving peer, and the default configuration is affected. It occurs only in bootstrap. A
  lookup ends with a request out when its `k` closest peers have answered while a request to a farther peer is
  still out, when it times out (60 s by default; the handler times a request out after 10 s), or when the
  application calls `finish()`. The next lookup then works with that peer's closest nodes to the previous target
  and loses its answer for the current one; the query statistics count the success. Nothing wrong reaches the
  application (`BootstrapOk` carries no peers); what changes is which peers the refresh dials, and so offers to
  the routing table.
- We have not measured how often any of the cases occurs on a public network. A reply names its query, not
  its request, so an observer outside the handler cannot tell which of a peer's requests a reply answers.

**Related.**
- [#4948](https://github.com/libp2p/rust-libp2p/issues/4948): after a timeout, a bootstrap sent a second
  `FIND_NODE` to the same peer under the same `QueryId` while the first was still out, and a handler
  `debug_assert` fired; [#4971](https://github.com/libp2p/rust-libp2p/pull/4971) then let the handler carry
  several requests per `QueryId`. That is the condition of case 3, seen in practice; neither changed how the
  replies are attributed.
- [#1567](https://github.com/libp2p/rust-libp2p/pull/1567) keeps one public `QueryId` across a query's phases
  on purpose. The patch keeps it.
- [#1144, review](https://github.com/libp2p/rust-libp2p/pull/1144#discussion_r287119797): noted that go-libp2p
  checks the echoed value against the one sent.
- [#6217](https://github.com/libp2p/rust-libp2p/issues/6217) (open): the shape of this crate's `PUT_VALUE`
  response. The check compares the key and value the crate decodes from a response (`protocol.rs`, lines
  547–556), independently of that issue.

### Expected behavior

1. A record for another key is not reported as the record found; with no other answer the query ends with
   `NotFound`.
2. An echo of another record does not count toward the quorum; the put ends with `QuorumFailed`.
3. The bucket refresh does not take R's reply to the earlier lookup. It takes R's reply to its own request
   and dials Y.
4. An echo from a peer that was never sent the record does not count toward the quorum; the put waits for A.

### Actual behavior

1. The record for K' is reported as `GetRecordOk::FoundRecord`, and the query ends with
   `FinishedWithNoAdditionalRecord`.
2. The put ends with `Ok`.
3. The refresh counts R's reply to the earlier lookup as R's answer, drops R's reply to its own request, dials
   X and never learns Y.
4. The put ends with `Ok` on B's echo alone, before A answers.

### Relevant log output

Master 7105dc9, rustc 1.98.1, `cargo test -p libp2p-kad --lib repro_ -- --nocapture --test-threads 1`:

```
running 4 tests
test behaviour::test::repro_put_echo_of_another_key_does_not_meet_the_quorum ... observed: PUT_VALUE of Key(b"put-key") to R with Quorum::One, R echoes Key(b"other-key"): put Ok = Some(true)
thread 'behaviour::test::repro_put_echo_of_another_key_does_not_meet_the_quorum' (3893383) panicked at protocols/kad/src/behaviour/test.rs:1867:5:
assertion `left == right` failed: an echo of another record does not acknowledge the record sent
  left: Some(true)
 right: Some(false)
FAILED
test behaviour::test::repro_put_quorum_not_met_by_a_peer_never_sent_the_record ... observed: PUT_VALUE sent to A only; B answers its FIND_NODE request with a PUT_VALUE echo: put Ok = Some(true)
thread 'behaviour::test::repro_put_quorum_not_met_by_a_peer_never_sent_the_record' (3893386) panicked at protocols/kad/src/behaviour/test.rs:2010:5:
assertion `left != right` failed: a peer that was never sent the record does not count toward the quorum
  left: Some(true)
 right: Some(true)
FAILED
test behaviour::test::repro_record_for_another_key_is_not_reported ... observed: get_record(Key(b"asked")), R replies with a record for Key(b"other"): FoundRecord with key Some(Key(b"other")), query ends Ok = Some(true)
thread 'behaviour::test::repro_record_for_another_key_is_not_reported' (3893389) panicked at protocols/kad/src/behaviour/test.rs:1820:5:
assertion `left == right` failed: a record for another key is not the record asked for
  left: (Some(Key(b"other")), Some(true))
 right: (None, Some(false))
FAILED
test behaviour::test::repro_reply_of_an_earlier_bootstrap_phase_is_not_taken ... observed: refresh successes 0 -> 1 (reply to the earlier phase) -> 1 (reply to its own request); dialed X true, Y false
thread 'behaviour::test::repro_reply_of_an_earlier_bootstrap_phase_is_not_taken' (3893390) panicked at protocols/kad/src/behaviour/test.rs:1936:5:
assertion `left == right` failed: the refresh takes R's reply to its own request, not the reply to the earlier lookup
  left: (0, 1, 1, true, false)
 right: (0, 0, 1, false, true)
FAILED
test result: FAILED. 0 passed; 4 failed; 0 ignored; 0 measured; 73 filtered out; finished in 0.01s
```

### Possible Solution

**Fix.**
- **Phase tokens.** A `Query` has a phase (0, then one more at each continuation under the same id), and a
  request carries `QueryPhaseId { query, phase }` through the handler in place of the `QueryId`; the handler
  stores and returns it as before. The dispatcher drops the outcome, reply or error, of a request of another
  phase, with a trace line. `handler` is a private module, so the public API does not change, and the public
  `QueryId` stays the same across phases.
- **Match check.** `QueryInfo::matches_response`: the reply is of the kind the current phase asks for, a
  `GET_VALUE` record has the requested key, and a `PUT_VALUE` echo has the sent key and value. A reply that does
  not match becomes `HandlerQueryErr::UnexpectedMessage` and fails the request through the existing arm; as with
  go's `ErrIncorrectRecord`, its closer peers are not used.
- **Quorum.** `Query::on_success` returns whether the query was waiting for the peer, and a `PUT_VALUE`
  acknowledgement counts toward the quorum only then (line 2525).
- The patch can be split into two PRs. The match check with the quorum guard (`behaviour.rs` and `query.rs`
  only) passes the 73 library tests and makes tests 1, 2 and 4 pass on its own; the phase tokens make test 3
  pass. (We checked the split on the master of 2026-10-27, whose `protocols/kad/src` differs from 7105dc9
  only in three one-line clean-ups, and did not re-run the split on 7105dc9.)

**Formally verified fix.** We implemented the phase tokens and the match check in our Verus port, and Verus now
proves that a reply the behaviour takes answers a request of the query's current phase, of that request's kind,
with a `GET_VALUE` record for the requested key and a `PUT_VALUE` echo of the sent key and value. The assumptions
that stood in for this are gone and the specification model is unchanged; the handler's contract, trusted as
before, now also states that the handler returns the token it was given. The quorum guard is not in the port,
where the phase check already rules out case 4; the patch has it so that case 4 stays closed if the two parts
land separately. With the patch on master 7105dc9, the crate's 73 library tests and the four tests above pass
(77 passed): the record for K' is not reported and the query ends `NotFound`; the mismatched echo fails the put
(`QuorumFailed`); the refresh ignores R's reply to the earlier lookup, takes its own and dials Y, not X; B's
echo does not count, so the put still waits for A:

```
observed: PUT_VALUE of Key(b"put-key") to R with Quorum::One, R echoes Key(b"other-key"): put Ok = Some(false)
observed: PUT_VALUE sent to A only; B answers its FIND_NODE request with a PUT_VALUE echo: put Ok = None
observed: get_record(Key(b"asked")), R replies with a record for Key(b"other"): FoundRecord with key None, query ends Ok = Some(false)
observed: refresh successes 0 -> 0 (reply to the earlier phase) -> 1 (reply to its own request); dialed X false, Y true
```

<details><summary>Patch against master 7105dc9</summary>

```diff
diff --git a/protocols/kad/src/behaviour.rs b/protocols/kad/src/behaviour.rs
index c1fa242d..96fe0cb4 100644
--- a/protocols/kad/src/behaviour.rs
+++ b/protocols/kad/src/behaviour.rs
@@ -50,12 +50,12 @@ use crate::{
     K_VALUE,
     addresses::Addresses,
     bootstrap,
-    handler::{Handler, HandlerEvent, HandlerIn, RequestId},
+    handler::{Handler, HandlerEvent, HandlerIn, HandlerQueryErr, RequestId},
     jobs::*,
     kbucket::{self, Distance, KBucketConfig, KBucketsTable, NodeStatus},
     protocol,
     protocol::{ConnectionType, KadPeer, ProtocolConfig},
-    query::{Query, QueryConfig, QueryId, QueryPool, QueryPoolState},
+    query::{Query, QueryConfig, QueryId, QueryPhaseId, QueryPool, QueryPoolState},
     record::{
         self, ProviderRecord, Record,
         store::{self, RecordStore},
@@ -1234,7 +1234,7 @@ where
                 let addrs = peer.multiaddrs.iter().cloned().collect();
                 query.peers.addresses.insert(peer.node_id, addrs);
             }
-            query.on_success(source, others_iter.map(|kp| kp.node_id))
+            query.on_success(source, others_iter.map(|kp| kp.node_id));
         }
     }
 
@@ -1452,6 +1452,7 @@ where
     /// Handles a finished (i.e. successful) query.
     fn query_finished(&mut self, q: Query) -> Option<Event> {
         let query_id = q.id();
+        let next_phase = q.next_phase();
         tracing::trace!(query=?query_id, "Query finished");
         match q.info {
             QueryInfo::Bootstrap {
@@ -1508,7 +1509,7 @@ where
                     };
                     let peers = self.kbuckets.closest_keys(&target);
                     self.queries
-                        .continue_iter_closest(query_id, target, peers, info);
+                        .continue_iter_closest(query_id, target, peers, info, next_phase);
                 } else {
                     step.last = true;
                     self.bootstrap_status.on_finish();
@@ -1570,8 +1571,12 @@ where
                         get_closest_peers_stats: q.stats,
                     },
                 };
-                self.queries
-                    .continue_fixed(query_id, q.peers.into_peerids_iter(), info);
+                self.queries.continue_fixed(
+                    query_id,
+                    q.peers.into_peerids_iter(),
+                    info,
+                    next_phase,
+                );
                 None
             }
 
@@ -1637,8 +1642,12 @@ where
                         get_closest_peers_stats: q.stats,
                     },
                 };
-                self.queries
-                    .continue_fixed(query_id, q.peers.into_peerids_iter(), info);
+                self.queries.continue_fixed(
+                    query_id,
+                    q.peers.into_peerids_iter(),
+                    info,
+                    next_phase,
+                );
                 None
             }
 
@@ -1690,6 +1699,7 @@ where
     /// Handles a query that timed out.
     fn query_timeout(&mut self, query: Query) -> Option<Event> {
         let query_id = query.id();
+        let next_phase = query.next_phase();
         tracing::trace!(query=?query_id, "Query timed out");
         match query.info {
             QueryInfo::Bootstrap {
@@ -1710,7 +1720,7 @@ where
                     };
                     let peers = self.kbuckets.closest_keys(&target);
                     self.queries
-                        .continue_iter_closest(query_id, target, peers, info);
+                        .continue_iter_closest(query_id, target, peers, info, next_phase);
                 } else {
                     step.last = true;
                     self.bootstrap_status.on_finish();
@@ -2285,6 +2295,44 @@ where
         connection: ConnectionId,
         event: THandlerOutEvent<Self>,
     ) {
+        // The outcome of a request is taken only by the phase of the query that sent it. A query
+        // keeps its ID across its phases (a bootstrap's lookups, a publication's lookup and its
+        // store) and the requests of a phase that has ended are not cancelled, so the outcome of
+        // such a request would otherwise be taken as the peer's answer for the current phase.
+        // A reply that does not answer the request (a reply of another kind, a GET_VALUE record
+        // for another key, a PUT_VALUE echo of another record) fails the request, as an
+        // unexpected message from the handler does.
+        let response_id = match &event {
+            HandlerEvent::FindNodeRes { query_id, .. }
+            | HandlerEvent::GetProvidersRes { query_id, .. }
+            | HandlerEvent::GetRecordRes { query_id, .. }
+            | HandlerEvent::PutRecordRes { query_id, .. }
+            | HandlerEvent::QueryError { query_id, .. } => Some(*query_id),
+            _ => None,
+        };
+        let event = match response_id.and_then(|id| Some((id, self.queries.get(&id.query)?))) {
+            Some((id, query)) if query.request_id() != id => {
+                tracing::trace!(
+                    peer=%source,
+                    query=?id.query,
+                    "Ignoring the outcome of a request of an earlier phase of the query"
+                );
+                return;
+            }
+            Some((id, query)) if !query.info.matches_response(&event) => {
+                tracing::debug!(
+                    peer=%source,
+                    query=?id.query,
+                    "Reply does not answer the request of the query"
+                );
+                HandlerEvent::QueryError {
+                    error: HandlerQueryErr::UnexpectedMessage,
+                    query_id: id,
+                }
+            }
+            _ => event,
+        };
+
         match event {
             HandlerEvent::ProtocolConfirmed { endpoint } => {
                 debug_assert!(self.connected_peers.contains(&source));
@@ -2334,6 +2382,7 @@ where
                 closer_peers,
                 query_id,
             } => {
+                let query_id = query_id.query;
                 self.discovered(&query_id, &source, closer_peers.iter());
             }
 
@@ -2367,6 +2416,7 @@ where
                 provider_peers,
                 query_id,
             } => {
+                let query_id = query_id.query;
                 let peers = closer_peers.iter().chain(provider_peers.iter());
                 self.discovered(&query_id, &source, peers);
                 if let Some(query) = self.queries.get_mut(&query_id) {
@@ -2399,6 +2449,7 @@ where
                 }
             }
             HandlerEvent::QueryError { query_id, error } => {
+                let query_id = query_id.query;
                 tracing::debug!(
                     peer=%source,
                     query=?query_id,
@@ -2463,6 +2514,7 @@ where
                 closer_peers,
                 query_id,
             } => {
+                let query_id = query_id.query;
                 if let Some(query) = self.queries.get_mut(&query_id) {
                     let stats = *query.stats();
                     if let QueryInfo::GetRecord {
@@ -2514,8 +2566,12 @@ where
             }
 
             HandlerEvent::PutRecordRes { query_id, .. } => {
+                let query_id = query_id.query;
                 if let Some(query) = self.queries.get_mut(&query_id) {
-                    query.on_success(&source, vec![]);
+                    // Only an acknowledgement the store phase waits for counts toward the quorum.
+                    if !query.on_success(&source, vec![]) {
+                        return;
+                    }
                     if let QueryInfo::PutRecord {
                         phase: PutRecordPhase::PutRecord { success, .. },
                         quorum,
@@ -2638,7 +2694,7 @@ where
                         }
                     }
                     QueryPoolState::Waiting(Some((query, peer_id))) => {
-                        let event = query.info.to_request(query.id());
+                        let event = query.info.to_request(query.request_id());
                         // TODO: AddProvider requests yield no response, so the query completes
                         // as soon as all requests have been sent. However, the handler should
                         // better emit an event when the request has been sent (and report
@@ -2649,7 +2705,7 @@ where
                             ..
                         } = &query.info
                         {
-                            query.on_success(&peer_id, vec![])
+                            query.on_success(&peer_id, vec![]);
                         }
 
                         if self.connected_peers.contains(&peer_id) {
@@ -3265,9 +3321,45 @@ pub enum QueryInfo {
 }
 
 impl QueryInfo {
+    /// Whether a reply answers a request of this query in its current phase: a
+    /// reply of the kind the phase's requests ask for, carrying a record for the
+    /// requested key (`GetRecord`) or the echo of the sent record (`PutRecord`).
+    /// An error is always the request's own.
+    fn matches_response(&self, event: &HandlerEvent) -> bool {
+        match (self, event) {
+            (QueryInfo::GetRecord { key, .. }, HandlerEvent::GetRecordRes { record, .. }) => {
+                record.as_ref().is_none_or(|record| record.key == *key)
+            }
+            (QueryInfo::GetProviders { .. }, HandlerEvent::GetProvidersRes { .. }) => true,
+            (
+                QueryInfo::PutRecord {
+                    record,
+                    phase: PutRecordPhase::PutRecord { .. },
+                    ..
+                },
+                HandlerEvent::PutRecordRes { key, value, .. },
+            ) => record.key == *key && record.value == *value,
+            (
+                QueryInfo::Bootstrap { .. }
+                | QueryInfo::GetClosestPeers { .. }
+                | QueryInfo::PutRecord {
+                    phase: PutRecordPhase::GetClosestPeers,
+                    ..
+                }
+                | QueryInfo::AddProvider {
+                    phase: AddProviderPhase::GetClosestPeers,
+                    ..
+                },
+                HandlerEvent::FindNodeRes { .. },
+            ) => true,
+            (_, HandlerEvent::QueryError { .. }) => true,
+            _ => false,
+        }
+    }
+
     /// Creates an event for a handler to issue an outgoing request in the
     /// context of a query.
-    fn to_request(&self, query_id: QueryId) -> HandlerIn {
+    fn to_request(&self, query_id: QueryPhaseId) -> HandlerIn {
         match &self {
             QueryInfo::Bootstrap { peer, .. } => HandlerIn::FindNodeReq {
                 key: peer.to_bytes(),
diff --git a/protocols/kad/src/handler.rs b/protocols/kad/src/handler.rs
index 0f18d77e..dd0db3cc 100644
--- a/protocols/kad/src/handler.rs
+++ b/protocols/kad/src/handler.rs
@@ -37,11 +37,11 @@ use libp2p_swarm::{
 };
 
 use crate::{
-    QueryId,
     behaviour::Mode,
     protocol::{
         KadInStreamSink, KadOutStreamSink, KadPeer, KadRequestMsg, KadResponseMsg, ProtocolConfig,
     },
+    query::QueryPhaseId,
     record::{self, Record},
 };
 
@@ -66,7 +66,7 @@ pub struct Handler {
 
     /// List of active outbound streams.
     outbound_substreams:
-        futures_bounded::FuturesTupleSet<io::Result<Option<KadResponseMsg>>, QueryId>,
+        futures_bounded::FuturesTupleSet<io::Result<Option<KadResponseMsg>>, QueryPhaseId>,
 
     /// Contains one [`oneshot::Sender`] per outbound stream that we have requested.
     pending_streams:
@@ -74,7 +74,7 @@ pub struct Handler {
 
     /// List of outbound substreams that are waiting to become active next.
     /// Contains the request we want to send, and the user data if we expect an answer.
-    pending_messages: VecDeque<(KadRequestMsg, QueryId)>,
+    pending_messages: VecDeque<(KadRequestMsg, QueryPhaseId)>,
 
     /// List of active inbound substreams with the state they are in.
     inbound_substreams: SelectAll<InboundSubstreamState>,
@@ -123,7 +123,7 @@ enum InboundSubstreamState {
     Cancelled,
 
     Poisoned {
-        phantom: PhantomData<QueryId>,
+        phantom: PhantomData<QueryPhaseId>,
     },
 }
 
@@ -205,7 +205,7 @@ pub enum HandlerEvent {
         /// Results of the request.
         closer_peers: Vec<KadPeer>,
         /// The user data passed to the `FindNodeReq`.
-        query_id: QueryId,
+        query_id: QueryPhaseId,
     },
 
     /// Same as `FindNodeReq`, but should also return the entries of the local providers list for
@@ -224,7 +224,7 @@ pub enum HandlerEvent {
         /// Known providers for this key.
         provider_peers: Vec<KadPeer>,
         /// The user data passed to the `GetProvidersReq`.
-        query_id: QueryId,
+        query_id: QueryPhaseId,
     },
 
     /// An error happened when performing a query.
@@ -232,7 +232,7 @@ pub enum HandlerEvent {
         /// The error that happened.
         error: HandlerQueryErr,
         /// The user data passed to the query.
-        query_id: QueryId,
+        query_id: QueryPhaseId,
     },
 
     /// The peer announced itself as a provider of a key.
@@ -258,7 +258,7 @@ pub enum HandlerEvent {
         /// Nodes closest to the key.
         closer_peers: Vec<KadPeer>,
         /// The user data passed to the `GetValue`.
-        query_id: QueryId,
+        query_id: QueryPhaseId,
     },
 
     /// Request to put a value in the dht records
@@ -275,7 +275,7 @@ pub enum HandlerEvent {
         /// The value of the stored record.
         value: Vec<u8>,
         /// The user data passed to the `PutValue`.
-        query_id: QueryId,
+        query_id: QueryPhaseId,
     },
 }
 
@@ -334,7 +334,7 @@ pub enum HandlerIn {
         /// Identifier of the node.
         key: Vec<u8>,
         /// ID of the query that generated this request.
-        query_id: QueryId,
+        query_id: QueryPhaseId,
     },
 
     /// Response to a `FindNodeReq`.
@@ -353,7 +353,7 @@ pub enum HandlerIn {
         /// Identifier being searched.
         key: record::Key,
         /// ID of the query that generated this request.
-        query_id: QueryId,
+        query_id: QueryPhaseId,
     },
 
     /// Response to a `GetProvidersReq`.
@@ -378,7 +378,7 @@ pub enum HandlerIn {
         /// Known provider for this key.
         provider: KadPeer,
         /// ID of the query that generated this request.
-        query_id: QueryId,
+        query_id: QueryPhaseId,
     },
 
     /// Request to retrieve a record from the DHT.
@@ -386,7 +386,7 @@ pub enum HandlerIn {
         /// The key of the record.
         key: record::Key,
         /// ID of the query that generated this request.
-        query_id: QueryId,
+        query_id: QueryPhaseId,
     },
 
     /// Response to a `GetRecord` request.
@@ -403,7 +403,7 @@ pub enum HandlerIn {
     PutRecord {
         record: Record,
         /// ID of the query that generated this request.
-        query_id: QueryId,
+        query_id: QueryPhaseId,
     },
 
     /// Response to a `PutRecord`.
@@ -554,7 +554,7 @@ impl Handler {
 
     /// Takes the given [`KadRequestMsg`] and composes it into an outbound request-response protocol
     /// handshake using a [`oneshot::channel`].
-    fn queue_new_stream(&mut self, id: QueryId, msg: KadRequestMsg) {
+    fn queue_new_stream(&mut self, id: QueryPhaseId, msg: KadRequestMsg) {
         let (sender, receiver) = oneshot::channel();
 
         self.pending_streams.push_back(sender);
@@ -1013,7 +1013,7 @@ impl futures::Stream for InboundSubstreamState {
 }
 
 /// Process a Kademlia message that's supposed to be a response to one of our requests.
-fn process_kad_response(event: KadResponseMsg, query_id: QueryId) -> HandlerEvent {
+fn process_kad_response(event: KadResponseMsg, query_id: QueryPhaseId) -> HandlerEvent {
     // TODO: must check that the response corresponds to the request
     match event {
         KadResponseMsg::Pong => {
diff --git a/protocols/kad/src/query.rs b/protocols/kad/src/query.rs
index a006321f..a01cd1f0 100644
--- a/protocols/kad/src/query.rs
+++ b/protocols/kad/src/query.rs
@@ -101,21 +101,21 @@ impl QueryPool {
         I: IntoIterator<Item = PeerId>,
     {
         let id = self.next_query_id();
-        self.continue_fixed(id, peers, info);
+        self.continue_fixed(id, peers, info, 0);
         id
     }
 
     /// Continues an earlier query with a fixed set of peers, reusing
     /// the given query ID, which must be from a query that finished
     /// earlier.
-    pub(crate) fn continue_fixed<I>(&mut self, id: QueryId, peers: I, info: QueryInfo)
+    pub(crate) fn continue_fixed<I>(&mut self, id: QueryId, peers: I, info: QueryInfo, phase: usize)
     where
         I: IntoIterator<Item = PeerId>,
     {
         assert!(!self.queries.contains_key(&id));
         let parallelism = self.config.replication_factor;
         let peer_iter = QueryPeerIter::Fixed(FixedPeersIter::new(peers, parallelism));
-        let query = Query::new(id, peer_iter, info);
+        let query = Query::new(id, phase, peer_iter, info);
         self.queries.insert(id, query);
     }
 
@@ -126,7 +126,7 @@ impl QueryPool {
         I: IntoIterator<Item = Key<PeerId>>,
     {
         let id = self.next_query_id();
-        self.continue_iter_closest(id, target, peers, info);
+        self.continue_iter_closest(id, target, peers, info, 0);
         id
     }
 
@@ -137,6 +137,7 @@ impl QueryPool {
         target: T,
         peers: I,
         info: QueryInfo,
+        phase: usize,
     ) where
         T: Into<KeyBytes> + Clone,
         I: IntoIterator<Item = Key<PeerId>>,
@@ -163,7 +164,7 @@ impl QueryPool {
             QueryPeerIter::Closest(ClosestPeersIter::with_config(cfg, target, peers))
         };
 
-        let query = Query::new(id, peer_iter, info);
+        let query = Query::new(id, phase, peer_iter, info);
         self.queries.insert(id, query);
     }
 
@@ -246,6 +247,18 @@ impl std::fmt::Display for QueryId {
     }
 }
 
+/// The identifier a request carries through the handler, and the handler returns
+/// with the request's outcome: the query that sent the request and the phase of
+/// that query. The [`QueryId`] survives a query's continuations (a bootstrap's
+/// lookups, a publication's lookup and its store); the phase does not, so that the
+/// outcome of a request of a phase that has ended is told apart from an outcome
+/// for the current phase.
+#[derive(Debug, Copy, Clone, Hash, PartialEq, Eq)]
+pub struct QueryPhaseId {
+    pub(crate) query: QueryId,
+    pub(crate) phase: usize,
+}
+
 /// The configuration for queries in a `QueryPool`.
 #[derive(Debug, Clone)]
 pub(crate) struct QueryConfig {
@@ -282,6 +295,9 @@ impl Default for QueryConfig {
 pub(crate) struct Query {
     /// The unique ID of the query.
     id: QueryId,
+    /// The phase of the query: 0 when it starts, one more at each continuation
+    /// under the same ID.
+    phase: usize,
     /// The peer iterator that drives the query state.
     pub(crate) peers: QueryPeers,
     /// Execution statistics of the query.
@@ -337,9 +353,10 @@ enum QueryPeerIter {
 
 impl Query {
     /// Creates a new query without starting it.
-    fn new(id: QueryId, peer_iter: QueryPeerIter, info: QueryInfo) -> Self {
+    fn new(id: QueryId, phase: usize, peer_iter: QueryPeerIter, info: QueryInfo) -> Self {
         Query {
             id,
+            phase,
             info,
             peers: QueryPeers {
                 addresses: Default::default(),
@@ -355,6 +372,19 @@ impl Query {
         self.id
     }
 
+    /// Gets the identifier the query's requests carry: its ID and its phase.
+    pub(crate) fn request_id(&self) -> QueryPhaseId {
+        QueryPhaseId {
+            query: self.id,
+            phase: self.phase,
+        }
+    }
+
+    /// Gets the phase of a continuation of the query under the same ID.
+    pub(crate) fn next_phase(&self) -> usize {
+        self.phase + 1
+    }
+
     /// Gets the current execution statistics of the query.
     pub(crate) fn stats(&self) -> &QueryStats {
         &self.stats
@@ -375,7 +405,9 @@ impl Query {
     /// Informs the query that the attempt to contact `peer` succeeded,
     /// possibly resulting in new peers that should be incorporated into
     /// the query, if applicable.
-    pub(crate) fn on_success<I>(&mut self, peer: &PeerId, new_peers: I)
+    ///
+    /// Returns `true` if the query was waiting for `peer`.
+    pub(crate) fn on_success<I>(&mut self, peer: &PeerId, new_peers: I) -> bool
     where
         I: IntoIterator<Item = PeerId>,
     {
@@ -387,6 +419,7 @@ impl Query {
         if updated {
             self.stats.success += 1;
         }
+        updated
     }
 
     /// Advances the state of the underlying peer iterator.
```

</details>

### Version

rust-libp2p `master` 7105dc9 (2026-12-11), `libp2p-kad` 0.50.0 (unreleased). The code quoted above is the same
in the released `libp2p-kad` 0.49.0.

### Would you like to work on fixing this bug?

Yes
