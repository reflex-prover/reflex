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
