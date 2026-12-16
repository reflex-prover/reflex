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
