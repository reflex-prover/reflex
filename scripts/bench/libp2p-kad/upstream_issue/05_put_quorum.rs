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
