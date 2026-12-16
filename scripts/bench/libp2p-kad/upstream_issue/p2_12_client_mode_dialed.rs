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
