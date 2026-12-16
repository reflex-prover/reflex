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
