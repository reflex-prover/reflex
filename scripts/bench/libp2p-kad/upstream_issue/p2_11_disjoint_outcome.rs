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
