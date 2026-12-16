// Case 2 through the public API. X holds 11 records; 90 queries to a silent peer Z leave the
// background jobs room for the remaining 10 (`JOBS_MAX_QUERIES` is 100), so the replication run that
// snapshots the 11 records starts only part of them. X then replaces every record with
// `put_record`, which publishes the new value at once. When capacity frees, the job publishes the
// copies left in its snapshot. Y must end up storing the new value for those keys. The test asserts
// the correct behaviour, so it fails on master and passes with the fix.
#[tokio::test]
async fn repro_stale_copy_does_not_overwrite_the_new_value_at_the_peer() {
    use std::collections::HashSet;

    use libp2p_swarm_test::SwarmExt;

    fn kad(k: identity::Keypair, x: bool) -> Behaviour<MemoryStore> {
        let local = k.public().to_peer_id();
        let mut cfg = Config::new(PROTOCOL_NAME);
        cfg.set_periodic_bootstrap_interval(None);
        cfg.set_query_timeout(Duration::from_secs(3));
        cfg.set_publication_interval(None);
        cfg.set_replication_interval(x.then_some(Duration::from_secs(1)));
        if x {
            // X's routing table holds only Y: Z must not join the lookups.
            cfg.set_kbucket_inserts(BucketInserts::Manual);
        }
        Behaviour::with_config(local, MemoryStore::new(local), cfg)
    }
    const OLD: &[u8] = b"old";
    const NEW: &[u8] = b"new";
    let run = async {
        let mut x = Swarm::new_ephemeral_tokio(|k| kad(k, true));
        let mut y = Swarm::new_ephemeral_tokio(|k| kad(k, false));
        let mut z = Swarm::new_ephemeral_tokio(|k| kad(k, false));
        let (yaddr, _) = y.listen().with_memory_addr_external().await;
        z.listen().with_memory_addr_external().await;
        for s in [&mut x, &mut y, &mut z] {
            s.behaviour_mut().set_mode(Some(Mode::Server));
        }
        let (yid, zid) = (*y.local_peer_id(), *z.local_peer_id());
        x.behaviour_mut().add_address(&yid, yaddr);
        x.connect(&mut y).await;
        x.connect(&mut z).await; // Z is never polled again: requests to it wait for the timeout

        let keys: Vec<Key> = (0..11u8).map(|i| Key::new(&vec![b'k', i])).collect();
        for k in &keys {
            x.behaviour_mut()
                .store_mut()
                .put(Record::new(k.clone(), OLD.to_vec()))
                .unwrap();
        }
        for i in 0..90u32 {
            let filler = Record::new(Key::new(&i.to_be_bytes().to_vec()), b"filler".to_vec());
            x.behaviour_mut()
                .put_record_to(filler, std::iter::once(zid), Quorum::One);
        }
        // X alone (Y is not polled, so lookups wait): the replication run takes its snapshot
        // and starts the publications the capacity allows.
        let deadline = tokio::time::sleep(Duration::from_millis(1800));
        tokio::pin!(deadline);
        loop {
            tokio::select! {
                _ = &mut deadline => break,
                _ = x.next_swarm_event() => {}
            }
        }
        let started: HashSet<Key> = x
            .behaviour_mut()
            .iter_queries()
            .filter_map(|q| match q.info() {
                QueryInfo::PutRecord { record, .. } if keys.contains(&record.key) => {
                    Some(record.key.clone())
                }
                _ => None,
            })
            .collect();
        for k in &keys {
            x.behaviour_mut()
                .put_record(Record::new(k.clone(), NEW.to_vec()), Quorum::One)
                .unwrap();
        }
        let deadline = tokio::time::sleep(Duration::from_secs(4));
        tokio::pin!(deadline);
        loop {
            tokio::select! {
                _ = &mut deadline => break,
                _ = x.next_swarm_event() => {}
                _ = y.next_swarm_event() => {}
            }
        }
        // What Y stores now, for the keys whose publication the run had started before the
        // replacement and for the keys still in the job's snapshot.
        let mut count = [[0; 2]; 2];
        for k in &keys {
            let at_y = y.behaviour_mut().store_mut().get(k).map(|r| r.value.clone());
            let old_at_y = at_y.as_deref() == Some(OLD);
            count[usize::from(!started.contains(k))][usize::from(!old_at_y)] += 1;
        }
        let x_new = keys.iter().all(|k| {
            x.behaviour_mut().store_mut().get(k).map(|r| r.value.clone()) == Some(NEW.to_vec())
        });
        (count, x_new)
    };
    let (count, x_new) = tokio::time::timeout(Duration::from_secs(30), run)
        .await
        .expect("the scenario completes within 30 s");
    println!(
        "observed: X replaced all 11 records with put_record (X stores the new value = {x_new}); Y stores, for the {} keys whose publication had started: old = {}, new = {}; for the {} keys left in the job's snapshot: old = {}, new = {}",
        count[0][0] + count[0][1],
        count[0][0],
        count[0][1],
        count[1][0] + count[1][1],
        count[1][0],
        count[1][1]
    );
    assert!(x_new);
    assert!(count[1][0] + count[1][1] > 0, "some copies were left in the snapshot");
    assert_eq!(
        count[1][0], 0,
        "Y stores the old value for a key X replaced before the job published it"
    );
}
