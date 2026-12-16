// The wire TTL floors the lifetime left, and wraps a long one. Each test asserts the correct
// behaviour, so it fails on master and passes with the fix.

use libp2p_swarm_test::SwarmExt as _;

/// B sends X a PUT_VALUE (`put_record_to`) for a record with `left` to live, over a connection
/// that is already open. Returns how long X's stored copy has to live.
async fn repro_lifetime_at_receiver(left: Duration) -> Duration {
    let behaviour = |keypair: identity::Keypair| {
        let id = keypair.public().to_peer_id();
        let mut config = Config::new(PROTOCOL_NAME);
        config
            .set_replication_interval(None)
            .set_publication_interval(None)
            .set_provider_publication_interval(None)
            .set_periodic_bootstrap_interval(None)
            .set_automatic_bootstrap_throttle(None);
        Behaviour::with_config(id, MemoryStore::new(id), config)
    };
    let mut x = Swarm::new_ephemeral_tokio(behaviour);
    let mut b = Swarm::new_ephemeral_tokio(behaviour);
    x.listen().with_memory_addr_external().await;
    b.connect(&mut x).await;
    let x_id = *x.local_peer_id();

    let key = record::Key::from(random_multihash());
    let mut record = Record::new(key.clone(), vec![4, 2]);
    record.expires = Some(Instant::now() + left);
    b.behaviour_mut()
        .put_record_to(record, std::iter::once(x_id), Quorum::One);
    let b_task = tokio::spawn(b.loop_on_next());
    loop {
        if let SwarmEvent::Behaviour(Event::InboundRequest {
            request: InboundRequest::PutRecord { .. },
        }) = x.next_swarm_event().await
        {
            break;
        }
    }
    b_task.abort();
    let now = Instant::now();
    let stored = x
        .behaviour_mut()
        .store_mut()
        .get(&key)
        .expect("X stored the record")
        .into_owned();
    stored
        .expires
        .expect("X's record TTL bounds every stored record")
        .saturating_duration_since(now)
}

/// A record with less than a second left must not outlive that second at the receiver by more
/// than the rounding. (On master it is sent with `ttl = 0`, "does not expire", and the receiver
/// gives it its own record TTL, 48 h by default.) The 1.6 s case is a control.
#[tokio::test]
async fn repro_subsecond_lifetime_stays_finite_at_the_receiver() {
    let short = repro_lifetime_at_receiver(Duration::from_millis(600)).await;
    let control = repro_lifetime_at_receiver(Duration::from_millis(1600)).await;
    println!("observed: sender had 600 ms left: X keeps the record for {short:?}");
    println!("observed: sender had 1600 ms left: X keeps the record for {control:?}");
    assert!(
        short <= Duration::from_secs(2),
        "a record with 600 ms left is kept for {short:?} by the receiver"
    );
    assert!(control <= Duration::from_secs(3));
}

/// A lifetime above `u32::MAX` seconds must not wrap on the wire. (On master 2^32 + 7 seconds
/// arrive as 6; without the wrap the receiver's own record TTL, 48 h, bounds it.)
#[tokio::test]
async fn repro_long_lifetime_does_not_wrap_at_the_receiver() {
    let kept = repro_lifetime_at_receiver(Duration::from_secs(u32::MAX as u64 + 8)).await;
    println!("observed: sender had 2^32 + 7 s left: X keeps the record for {kept:?}");
    assert!(
        kept > Duration::from_secs(3600),
        "a record with more than 136 years left is kept for {kept:?} by the receiver"
    );
}
