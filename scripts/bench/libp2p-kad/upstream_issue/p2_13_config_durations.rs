// `Config` durations the behaviour panics on. Each test asserts the correct behaviour (no
// panic), so it fails on master and passes once the setters bound what they accept.

use libp2p_swarm_test::SwarmExt as _;

/// A configuration with the periodic jobs and the bootstraps disabled, so that only the duration
/// under test is in play.
fn repro_config() -> Config {
    let mut config = Config::new(PROTOCOL_NAME);
    config
        .set_replication_interval(None)
        .set_publication_interval(None)
        .set_provider_publication_interval(None)
        .set_periodic_bootstrap_interval(None)
        .set_automatic_bootstrap_throttle(None);
    config
}

fn repro_behaviour(config: Config) -> impl FnOnce(identity::Keypair) -> Behaviour<MemoryStore> {
    move |keypair| {
        let id = keypair.public().to_peer_id();
        Behaviour::with_config(id, MemoryStore::new(id), config)
    }
}

/// How a spawned swarm task ended, for the printed observation.
fn repro_outcome<T>(
    outcome: &Result<Result<T, tokio::task::JoinError>, tokio::time::error::Elapsed>,
) -> &'static str {
    match outcome {
        Ok(Ok(_)) => "X processed the request",
        Ok(Err(e)) if e.is_panic() => "X's task ended by a panic",
        Ok(Err(_)) => "X's task was cancelled",
        Err(_) => "nothing within 10 s",
    }
}

/// The local API: `put_record` computes `Instant::now() + record_ttl` (behaviour.rs:876).
#[test]
fn repro_max_record_ttl_put_record() {
    let local = PeerId::random();
    let mut config = repro_config();
    config.set_record_ttl(Some(Duration::MAX));
    let mut node = Behaviour::with_config(local, MemoryStore::new(local), config);
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        node.put_record(Record::new(random_multihash(), vec![4, 2]), Quorum::One)
            .expect("the store accepts the record")
    }));
    println!(
        "observed: record_ttl = Duration::MAX: put_record panicked = {}",
        result.is_err()
    );
    assert!(result.is_ok(), "the node panicked");
}

/// A peer's PUT_VALUE: `record_received` computes `now + exp_decrease(ttl, ..)`
/// (behaviour.rs:1866).
#[tokio::test]
async fn repro_max_record_ttl_peer_put_value() {
    let mut config = repro_config();
    config.set_record_ttl(Some(Duration::MAX));
    let mut x = Swarm::new_ephemeral_tokio(repro_behaviour(config));
    let mut b = Swarm::new_ephemeral_tokio(repro_behaviour(repro_config()));
    let (x_addr, _) = x.listen().with_memory_addr_external().await;
    let x_id = *x.local_peer_id();

    // X reports the request once it has processed it (the expiry is computed before).
    let x_task = tokio::spawn(async move {
        loop {
            if let SwarmEvent::Behaviour(Event::InboundRequest {
                request: InboundRequest::PutRecord { .. },
            }) = x.next_swarm_event().await
            {
                return;
            }
        }
    });

    // B knows X and stores a record: its lookup finds X, then it sends X a PUT_VALUE.
    b.behaviour_mut().add_address(&x_id, x_addr);
    b.behaviour_mut()
        .put_record(Record::new(random_multihash(), vec![4, 2]), Quorum::One)
        .unwrap();
    let b_task = tokio::spawn(b.loop_on_next());

    let outcome = tokio::time::timeout(Duration::from_secs(10), x_task).await;
    b_task.abort();
    let panicked = matches!(&outcome, Ok(Err(e)) if e.is_panic());
    println!(
        "observed: record_ttl = Duration::MAX: X panicked on a peer's PUT_VALUE = {panicked} ({})",
        repro_outcome(&outcome)
    );
    assert!(!panicked, "the node panicked");
}

/// A peer's ADD_PROVIDER: `provider_received` computes `Instant::now() + ttl` (behaviour.rs:1959).
#[tokio::test]
async fn repro_max_provider_ttl_peer_add_provider() {
    let mut config = repro_config();
    config.set_provider_record_ttl(Some(Duration::MAX));
    let mut x = Swarm::new_ephemeral_tokio(repro_behaviour(config));
    let mut b = Swarm::new_ephemeral_tokio(repro_behaviour(repro_config()));
    let (x_addr, _) = x.listen().with_memory_addr_external().await;
    let x_id = *x.local_peer_id();

    let x_task = tokio::spawn(async move {
        loop {
            if let SwarmEvent::Behaviour(Event::InboundRequest {
                request: InboundRequest::AddProvider { .. },
            }) = x.next_swarm_event().await
            {
                return;
            }
        }
    });

    // B knows X and announces itself as a provider: its lookup finds X, then it sends X an
    // ADD_PROVIDER.
    b.behaviour_mut().add_address(&x_id, x_addr);
    b.behaviour_mut()
        .start_providing(record::Key::from(random_multihash()))
        .unwrap();
    let b_task = tokio::spawn(b.loop_on_next());

    let outcome = tokio::time::timeout(Duration::from_secs(10), x_task).await;
    b_task.abort();
    let panicked = matches!(&outcome, Ok(Err(e)) if e.is_panic());
    println!(
        "observed: provider_record_ttl = Duration::MAX: X panicked on a peer's ADD_PROVIDER = {panicked} ({})",
        repro_outcome(&outcome)
    );
    assert!(!panicked, "the node panicked");
}

/// A connected peer meeting a full bucket becomes its pending node, due at
/// `Instant::now() + pending_timeout` (kbucket/bucket.rs:340).
#[tokio::test]
async fn repro_max_pending_timeout_peer_at_full_bucket() {
    let mut config = repro_config();
    config
        .set_kbucket_size(NonZeroUsize::new(1).unwrap())
        .set_kbucket_pending_timeout(Duration::MAX);
    let mut x = Swarm::new_ephemeral_tokio(repro_behaviour(config));
    let mut b = Swarm::new_ephemeral_tokio(repro_behaviour(repro_config()));
    let (x_addr, _) = x.listen().with_memory_addr_external().await;
    b.listen().with_memory_addr_external().await;
    let (x_id, b_id) = (*x.local_peer_id(), *b.local_peer_id());

    // X's bucket for B (size 1) is full: it holds a disconnected peer A.
    let bucket = |p: &PeerId| {
        kbucket::Key::from(x_id)
            .distance(&kbucket::Key::from(*p))
            .ilog2()
    };
    let a = std::iter::repeat_with(PeerId::random)
        .find(|a| bucket(a) == bucket(&b_id))
        .unwrap();
    x.behaviour_mut()
        .add_address(&a, "/memory/1".parse().unwrap());

    // X dials B. B sends X an ordinary request over that connection: X's handler confirms that B
    // speaks Kademlia, and X inserts B as a connected peer into the full bucket.
    x.connect(&mut b).await;
    b.behaviour_mut().add_address(&x_id, x_addr);
    b.behaviour_mut().get_closest_peers(PeerId::random());
    let b_task = tokio::spawn(b.loop_on_next());
    let x_task = tokio::spawn(async move {
        loop {
            if let SwarmEvent::Behaviour(Event::PendingRoutablePeer { peer, .. }) =
                x.next_swarm_event().await
            {
                return peer;
            }
        }
    });

    let outcome = tokio::time::timeout(Duration::from_secs(10), x_task).await;
    b_task.abort();
    let panicked = matches!(&outcome, Ok(Err(e)) if e.is_panic());
    println!(
        "observed: kbucket_pending_timeout = Duration::MAX: X panicked when B met its full bucket = {panicked} ({})",
        match &outcome {
            Ok(Ok(peer)) if *peer == b_id => "X made B the bucket's pending node",
            Ok(Ok(_)) => "X made another peer the pending node",
            Ok(Err(_)) => "X's task ended by a panic",
            Err(_) => "nothing within 10 s",
        }
    );
    assert!(!panicked, "the node panicked");
}

/// A zero job interval re-arms the job for "now", and its `poll` asserts that the next run lies
/// ahead (jobs.rs:251).
#[test]
fn repro_zero_replication_interval_first_poll() {
    let local = PeerId::random();
    let mut config = repro_config();
    config.set_replication_interval(Some(Duration::ZERO));
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let mut node = Behaviour::with_config(local, MemoryStore::new(local), config);
        let mut cx = std::task::Context::from_waker(futures::task::noop_waker_ref());
        let _ = NetworkBehaviour::poll(&mut node, &mut cx);
    }));
    println!(
        "observed: replication interval Duration::ZERO: the first poll panicked = {}",
        result.is_err()
    );
    assert!(result.is_ok(), "the node panicked");
}

/// A job interval that cannot be added to a clock reading panics in the job's constructor
/// (jobs.rs:153).
#[test]
fn repro_max_replication_interval_constructor() {
    let local = PeerId::random();
    let mut config = repro_config();
    config.set_replication_interval(Some(Duration::MAX));
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _node = Behaviour::with_config(local, MemoryStore::new(local), config);
    }));
    println!(
        "observed: replication interval Duration::MAX: with_config panicked = {}",
        result.is_err()
    );
    assert!(result.is_ok(), "the node panicked");
}
