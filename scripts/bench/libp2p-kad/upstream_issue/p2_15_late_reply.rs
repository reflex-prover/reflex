/// Not part of an issue draft; kept to show the behaviour on master. X asks Y and Z for a record.
/// While Y's request is in flight, a second dial to Y at an unreachable address fails, which
/// fails Y in every query; then Y answers. Z, never polled, keeps the query running. The test
/// asserts that a reply from a peer the query counts as failed is not reported.
#[tokio::test]
async fn repro_late_reply_from_failed_peer_is_not_reported() {
    use libp2p_swarm::dial_opts::{DialOpts, PeerCondition};
    use libp2p_swarm_test::SwarmExt;

    fn kad(k: identity::Keypair) -> Behaviour<MemoryStore> {
        let local = k.public().to_peer_id();
        let mut cfg = Config::new(PROTOCOL_NAME);
        cfg.set_periodic_bootstrap_interval(None);
        Behaviour::with_config(local, MemoryStore::new(local), cfg)
    }
    async fn drive_one(s: &mut Swarm<Behaviour<MemoryStore>>, d: Duration) -> Vec<SwarmEvent<Event>> {
        let mut evs = vec![];
        let deadline = tokio::time::sleep(d);
        tokio::pin!(deadline);
        loop {
            tokio::select! {
                _ = &mut deadline => return evs,
                ev = s.next_swarm_event() => evs.push(ev),
            }
        }
    }

    let mut x = Swarm::new_ephemeral_tokio(kad);
    let mut y = Swarm::new_ephemeral_tokio(kad);
    let mut z = Swarm::new_ephemeral_tokio(kad);
    let (zaddr, _) = z.listen().with_memory_addr_external().await;
    z.behaviour_mut().set_mode(Some(Mode::Server));
    let zid = *z.local_peer_id();
    let (yaddr, _) = y.listen().with_memory_addr_external().await;
    x.listen().with_memory_addr_external().await;
    x.behaviour_mut().set_mode(Some(Mode::Server));
    y.behaviour_mut().set_mode(Some(Mode::Server));
    let yid = *y.local_peer_id();
    let key = Key::new(&b"late-reply".to_vec());
    y.behaviour_mut().store.put(Record::new(key.clone(), b"v".to_vec())).unwrap();
    x.behaviour_mut().add_address(&yid, yaddr);
    x.behaviour_mut().add_address(&zid, zaddr);
    x.connect(&mut y).await;
    x.connect(&mut z).await;

    let qid = x.behaviour_mut().get_record(key);
    let _ = drive_one(&mut x, Duration::from_millis(300)).await;
    let r = x.dial(
        DialOpts::peer_id(yid)
            .addresses(vec!["/memory/4242424242".parse().unwrap()])
            .condition(PeerCondition::Always)
            .build(),
    );
    let evs = drive_one(&mut x, Duration::from_millis(300)).await;
    let dial_failed = r.is_err()
        || evs.iter().any(|e| matches!(e, SwarmEvent::OutgoingConnectionError { peer_id: Some(p), .. } if *p == yid));
    assert!(dial_failed, "the dial to Y at an unreachable address failed");

    let mut found_from_y = None;
    let deadline = tokio::time::sleep(Duration::from_secs(2));
    tokio::pin!(deadline);
    loop {
        tokio::select! {
            _ = &mut deadline => break,
            ev = x.next_swarm_event() => {
                if let SwarmEvent::Behaviour(Event::OutboundQueryProgressed {
                    id, result: QueryResult::GetRecord(Ok(GetRecordOk::FoundRecord(pr))), stats, ..
                }) = ev {
                    if id == qid && pr.peer == Some(yid) {
                        found_from_y = Some((stats.num_requests(), stats.num_successes(), stats.num_failures()));
                        break;
                    }
                }
            }
            _ = y.next_swarm_event() => {}
        }
    }
    println!(
        "observed: a dial to Y failed while Y's request was in flight; FoundRecord from Y reported, \
         with the query's (requests, successes, failures) = {found_from_y:?}"
    );
    assert!(found_from_y.is_none(), "Y's reply, after the query failed Y, was reported");
}
