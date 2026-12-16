# kad: `Duration::MAX` or zero durations in `Config` panic the node; with a `Duration::MAX` record TTL, any peer's PUT_VALUE does

### Summary

`Config::set_record_ttl`, `set_provider_record_ttl`, `set_kbucket_pending_timeout` and the three job-interval
setters store any `Duration`. The behaviour adds these durations to
clock readings, and `Instant + Duration` panics on overflow, in release builds too. With
`set_record_ttl(Some(Duration::MAX))`, a PUT_VALUE request from any peer panics the node in
`record_received`, and an ADD_PROVIDER request does the same with the provider TTL. With
`set_kbucket_pending_timeout(Duration::MAX)`, `KBucket::insert` panics when a connected peer arrives at a full
bucket. A zero job interval fails the job's `assert!` as soon as its first run ends, and a `Duration::MAX` interval
panics in `Behaviour::with_config`.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying
rust-libp2p's Kademlia behaviour against a model of the libp2p Kademlia DHT specification and the Kademlia paper
with [Verus](https://github.com/verus-lang/verus), and the verifier could not prove, for this code path, that
the additions `now + ttl` in `record_received` and `provider_received`, `Instant::now() + pending_timeout` in
`KBucket::insert` and `now + interval` in the jobs cannot overflow `Instant`, nor that a job's next run lies
ahead of the run that scheduled it (the `assert!` in the jobs' `poll`). It proves both once the durations are
bounded and the job intervals are positive, which `Config`'s setters do not ensure. The tests below reproduce
the behaviour on master.
**LLM disclosure:** LLM tools helped us write the proof annotations, the tests and this text. The finding comes
from the verification.

**Where.** `protocols/kad/src/behaviour.rs`, `Config` (master 7105dc9; the same in libp2p-kad 0.49.0). These
setters store their argument unchecked: `set_record_ttl` (lines 299–302), `set_replication_interval`
(330–333), `set_publication_interval` (348–351), `set_provider_record_ttl` (358–361),
`set_provider_publication_interval` (370–373) and `set_kbucket_pending_timeout` (434–437). For example:

```rust
    pub fn set_record_ttl(&mut self, record_ttl: Option<Duration>) -> &mut Self {
        self.record_ttl = record_ttl;
        self
    }
```

The values are added to clock readings here:
- `record_received`, lines 1864–1866, on every PUT_VALUE request:
  `.map(|ttl| now + exp_decrease(ttl, num_beyond_k))`.
- `provider_received`, line 1959, on every ADD_PROVIDER request:
  `expires: self.provider_record_ttl.map(|ttl| Instant::now() + ttl)`.
- `put_record`, line 876, and `put_record_to`, line 921, on the local API:
  `.or_else(|| self.record_ttl.map(|ttl| Instant::now() + ttl))`.
- `kbucket/bucket.rs`, `KBucket::insert`, line 340. This runs when a connected peer meets a full bucket whose
  least-recently seen node is disconnected: `replace: Instant::now() + self.pending_timeout`.
- `jobs.rs`, `PutRecordJob::new`, lines 153 and 155, and `AddProviderJob::new`, line 274:
  `now + replicate_interval`, `now + i`.

A zero interval fails the assertion that ends a run, in `PutRecordJob::poll` (lines 248–251) and
`AddProviderJob::poll` (lines 328–331):

```rust
            let deadline = now + self.inner.interval;
            let delay = Delay::new(self.inner.interval);
            self.inner.state = PeriodicJobState::Waiting(delay, deadline);
            assert!(!self.inner.check_ready(cx, now));
```

Two more setters were affected until 2026-11-19, when the workspace moved from futures-timer 3.0.3 to 3.0.4
(a86856b, #6747). futures-timer 3.0.3 computes `Instant::now() + dur` in `Delay::new`, so a `Duration::MAX`
`set_periodic_bootstrap_interval` panicked in `bootstrap::Status::new` (`bootstrap.rs:41`), and a
`Duration::MAX` `set_substreams_timeout` panicked the connection's task at the handler's timer for an outbound
substream (`handler.rs:466`). We saw both on master c449090 in October. futures-timer 3.0.4 saturates
instead, and on master 7105dc9 both cases run without a panic, so they are not part of this report. A build
of `libp2p-kad` 0.49.0 whose lock file still has futures-timer 3.0.3 is affected.

The libp2p Kademlia DHT specification does not cover these values; they are the crate's own configuration. The
setters' documentation does not forbid them. `set_record_ttl` says "`None` means records never expire",
`set_replication_interval` says "`None` means that stored records are never re-replicated", and
`set_kbucket_pending_timeout` gives only the default, "60 s". That setter takes a plain `Duration` with no
`None`, so `Duration::MAX` is the obvious way to say "never".

**Scenario.** The one a peer triggers:
1. An application wants records that never expire locally and calls
   `Config::set_record_ttl(Some(Duration::MAX))`. The node runs in server mode.
2. Any peer sends the node an ordinary PUT_VALUE request (for example through `put_record`, when the node is
   among the closest peers to the key).
3. `record_received` computes `now + exp_decrease(ttl, num_beyond_k)`, the addition overflows, and the node
   panics: "overflow when adding duration to instant".

The same happens with `set_provider_record_ttl` and an ADD_PROVIDER request, and with
`set_kbucket_pending_timeout` when a peer connects into a full bucket. The job intervals panic without a peer.

**Reproduction.** Six scenarios, in-process; those with a peer use two in-memory swarms:
1. A node with `record_ttl = Duration::MAX` calls `put_record`. It panics at `behaviour.rs:876:51`.
2. B knows X's address and calls `put_record`; its lookup finds X, and B sends X a PUT_VALUE. X, with
   `record_ttl = Duration::MAX`, panics at `behaviour.rs:1866:24`.
3. The same with `start_providing`: B sends X an ADD_PROVIDER. X, with `provider_record_ttl = Duration::MAX`,
   panics at `behaviour.rs:1959:61`.
4. X has buckets of size 1 and `kbucket_pending_timeout = Duration::MAX`, and knows a disconnected peer A in
   the bucket that B falls into. X dials B, and B sends X an ordinary request. X's handler confirms that B
   speaks Kademlia, and X, inserting B into the full bucket, panics at `kbucket/bucket.rs:340:38`.
5. A node with `replication_interval = Duration::ZERO` is polled once. It panics at `jobs.rs:251:13`,
   "assertion failed: !self.inner.check_ready(cx, now)".
6. A node is built with `replication_interval = Duration::MAX`. It panics at `jobs.rs:153:24`.

Every panic except 5 reads "overflow when adding duration to instant".

The tests assert the correct behaviour, which is that the node does not panic. All six fail on master 7105dc9
(output below) and pass with the patch below.

To run them, append the tests to `protocols/kad/src/behaviour/test.rs` and run
`cargo test -p libp2p-kad --lib repro_ -- --nocapture`.

<details><summary>Tests</summary>

```rust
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
```

</details>

**Impact.**
- **Who triggers it.** The values come from the local configuration. Once a node is configured with them, the
  trigger is:
  - for the two TTLs: any peer that sends an ordinary PUT_VALUE or ADD_PROVIDER request;
  - for the pending timeout: any peer that connects into a full bucket;
  - for the job intervals: the node itself, on construction or on its first poll.
- **The default configuration is not affected.** The defaults are 48 h TTLs; 1 h, 22 h and 12 h job
  intervals; and a 60 s pending timeout.
- **What happens.** The panics unwind out of `Swarm::poll`, so whatever drives the swarm ends: its task, or
  the whole process under `panic = "abort"`.
- **Conditions for the TTL panics.** A PUT_VALUE reaches `record_received` only if X runs in server mode
  (`handler.rs:607–612`). The request must not name X as the record's publisher, since `record_received`
  returns early for that (`behaviour.rs:1838`). An ADD_PROVIDER must name the sender as the provider
  (`behaviour.rs:2417`).
- **Which values overflow.** Only very large values overflow: on Linux, `Instant` holds its seconds in an
  `i64`, so in practice this means `Duration::MAX` or `Duration::from_secs(u64::MAX)`. A 100-year TTL works.
- **When the halving saves a node.** For records, `exp_decrease` halves the TTL once for each routing-table
  entry beyond the replication factor `k` that lies no farther from X than the key does
  (`count_nodes_between`, `kbucket.rs:322`). With `Duration::MAX`, the addition overflows after zero or one
  halving, so X is spared only when at least `k + 2` of its entries (22 by default) lie that close. Where node
  IDs are spread uniformly, a node has on average about as many such entries as its rank among the nodes
  closest to the key, whatever the size of the network. PUT_VALUE requests go to the `k` closest nodes the
  sender finds, so the closest of them are not spared. A sender can also choose the key.

**Related.**
- [#4555](https://github.com/libp2p/rust-libp2p/issues/4555), [#4559](https://github.com/libp2p/rust-libp2p/pull/4559)
  and [#4641](https://github.com/libp2p/rust-libp2p/issues/4641): the same panic in `libp2p-swarm`, from
  `idle_connection_timeout(Duration::MAX)`. It was fixed at the use site with `checked_add_fraction`
  (`swarm/src/connection.rs:516`). In #4641 a maintainer writes: "We still need to properly deal with all
  cases where users give us a very long duration".
- [#5943](https://github.com/libp2p/rust-libp2p/issues/5943) and its open fix
  [#5967](https://github.com/libp2p/rust-libp2p/pull/5967): the same overflow in mDNS, from a received TTL.
- [#6619](https://github.com/libp2p/rust-libp2p/pull/6619): rendezvous caps a received TTL before it builds
  an expiry timer.
- A review comment on [telcoin-network #1299](https://github.com/Telcoin-Association/telcoin-network/pull/1299)
  works out that a zero `set_replication_interval` panics at the same assertion (libp2p-kad 0.48.0). That
  project now validates its configuration at start-up.

### Expected behavior

A duration that a `Config` setter accepts does not make the node panic later. The setter bounds or rejects a
value the behaviour cannot use, or the behaviour saturates where it adds the value to the current time.

### Actual behavior

The setters store any `Duration`. A `Duration::MAX` record or provider TTL panics the node on the next
PUT_VALUE or ADD_PROVIDER request from any peer, and on the node's own `put_record`. A `Duration::MAX` pending
timeout panics it when a connected peer arrives at a full bucket. A `Duration::MAX` job interval panics in
`Behaviour::with_config`, and a zero job interval on the first poll.

### Relevant log output

Master 7105dc9, rustc 1.98.1, `cargo test -p libp2p-kad --lib repro_ -- --nocapture --test-threads 1`:

```
running 6 tests
test behaviour::test::repro_max_pending_timeout_peer_at_full_bucket ... 
thread 'behaviour::test::repro_max_pending_timeout_peer_at_full_bucket' (161305) panicked at protocols/kad/src/kbucket/bucket.rs:340:38:
overflow when adding duration to instant
observed: kbucket_pending_timeout = Duration::MAX: X panicked when B met its full bucket = true (X's task ended by a panic)
thread 'behaviour::test::repro_max_pending_timeout_peer_at_full_bucket' (161305) panicked at protocols/kad/src/behaviour/test.rs:1878:5:
the node panicked
FAILED
test behaviour::test::repro_max_provider_ttl_peer_add_provider ... 
thread 'behaviour::test::repro_max_provider_ttl_peer_add_provider' (161307) panicked at protocols/kad/src/behaviour.rs:1959:61:
overflow when adding duration to instant
observed: provider_record_ttl = Duration::MAX: X panicked on a peer's ADD_PROVIDER = true (X's task ended by a panic)
thread 'behaviour::test::repro_max_provider_ttl_peer_add_provider' (161307) panicked at protocols/kad/src/behaviour/test.rs:1821:5:
the node panicked
FAILED
test behaviour::test::repro_max_record_ttl_peer_put_value ... 
thread 'behaviour::test::repro_max_record_ttl_peer_put_value' (161308) panicked at protocols/kad/src/behaviour.rs:1866:24:
overflow when adding duration to instant
observed: record_ttl = Duration::MAX: X panicked on a peer's PUT_VALUE = true (X's task ended by a panic)
thread 'behaviour::test::repro_max_record_ttl_peer_put_value' (161308) panicked at protocols/kad/src/behaviour/test.rs:1782:5:
the node panicked
FAILED
test behaviour::test::repro_max_record_ttl_put_record ... 
thread 'behaviour::test::repro_max_record_ttl_put_record' (161309) panicked at protocols/kad/src/behaviour.rs:876:51:
overflow when adding duration to instant
observed: record_ttl = Duration::MAX: put_record panicked = true
thread 'behaviour::test::repro_max_record_ttl_put_record' (161309) panicked at protocols/kad/src/behaviour/test.rs:1742:5:
the node panicked
FAILED
test behaviour::test::repro_max_replication_interval_constructor ... 
thread 'behaviour::test::repro_max_replication_interval_constructor' (161310) panicked at protocols/kad/src/jobs.rs:153:24:
overflow when adding duration to instant
observed: replication interval Duration::MAX: with_config panicked = true
thread 'behaviour::test::repro_max_replication_interval_constructor' (161310) panicked at protocols/kad/src/behaviour/test.rs:1914:5:
the node panicked
FAILED
test behaviour::test::repro_zero_replication_interval_first_poll ... 
thread 'behaviour::test::repro_zero_replication_interval_first_poll' (161311) panicked at protocols/kad/src/jobs.rs:251:13:
assertion failed: !self.inner.check_ready(cx, now)
observed: replication interval Duration::ZERO: the first poll panicked = true
thread 'behaviour::test::repro_zero_replication_interval_first_poll' (161311) panicked at protocols/kad/src/behaviour/test.rs:1897:5:
the node panicked
FAILED
test result: FAILED. 0 passed; 6 failed; 0 ignored; 0 measured; 73 filtered out; finished in 0.03s
```

### Possible Solution

**Fix.**
- The patch makes the six setters above bound what they store. A
  duration is capped at 100 years, compared as a whole `Duration`; a shorter one is kept as it is. The
  bound follows `Instant`'s documentation: "For cross-platform code, you can comfortably use durations of up
  to around one hundred years." The range of an `Instant` is platform-specific, so a fixed cap rests on that
  statement; the alternative below does not.
- A zero job interval disables the job, as `None` does. A caller that passed `Some(Duration::ZERO)` now gets
  no job instead of a panic. The setters keep their signatures; their documentation states the cap and the
  zero case.
- Alternatives:
  - Saturate at each use site, as `libp2p-swarm` does with `checked_add_fraction`, with the zero intervals
    still handled in the setters. This needs no assumption about the platform's range.
  - Reject the values in the setters with a panic. That moves the panic to configuration time, and a setter
    returning `&mut Self` cannot report an error.

**Formally verified fix.** We implemented the repair in our Verus port. Verus now proves that every setter
of a field `with_config` relies on keeps `Config` well-formed: both TTLs, the periodic bootstrap interval and
the pending timeout are bounded, and each job interval is `None` or positive and bounded. So
`Behaviour::with_config`, `record_received`, `provider_received`, `put_record`, `put_record_to`,
`KBucket::insert` and the jobs' constructors and `poll`s verify with no precondition on the caller, and
`with_config`'s former precondition is deleted. Two facts are trusted. `Config::new`'s defaults are
well-formed, by inspection. And "bounded" means at most a number of seconds that, by a trusted axiom of the
port, can be added to any clock reading the platform returns; the proof does not establish that range. The port
caps at `u32::MAX` seconds under an axiom of that size. The upstream patch caps at 100 years, compared as a
whole `Duration`, which only weakens what the axiom must provide; that change of the constant and the
comparison has not been re-verified in the port. The port also caps the periodic bootstrap interval; the upstream patch leaves that
setter alone, because futures-timer 3.0.4 saturates. With the patch on master 7105dc9, the crate's 73
library tests and the six tests above pass (79 passed):
- `put_record` and `with_config` return, and the first poll runs.
- X stores the peer's record and its provider record, and reports both requests.
- X makes B the bucket's pending node.

```
observed: replication interval Duration::ZERO: the first poll panicked = false
observed: record_ttl = Duration::MAX: put_record panicked = false
observed: replication interval Duration::MAX: with_config panicked = false
observed: provider_record_ttl = Duration::MAX: X panicked on a peer's ADD_PROVIDER = false (X processed the request)
observed: kbucket_pending_timeout = Duration::MAX: X panicked when B met its full bucket = false (X made B the bucket's pending node)
observed: record_ttl = Duration::MAX: X panicked on a peer's PUT_VALUE = false (X processed the request)
```

<details><summary>Patch against master 7105dc9</summary>

```diff
diff --git a/protocols/kad/src/behaviour.rs b/protocols/kad/src/behaviour.rs
index c1fa242d0..0f4221302 100644
--- a/protocols/kad/src/behaviour.rs
+++ b/protocols/kad/src/behaviour.rs
@@ -217,6 +217,33 @@ pub enum Caching {
     Enabled { max_peers: u16 },
 }
 
+/// The longest duration a [`Config`] setter keeps: 100 years of 365 days.
+///
+/// The behaviour adds the configured durations to clock readings (`Instant + Duration`),
+/// which panics on overflow. A longer duration is capped to this one: std documents
+/// durations of up to around one hundred years as safe to add on every platform.
+const MAX_CONFIG_DURATION: Duration = Duration::from_secs(100 * 365 * 24 * 60 * 60);
+
+/// Caps a duration at [`MAX_CONFIG_DURATION`]. A shorter duration is kept as it is.
+fn cap_duration(duration: Duration) -> Duration {
+    if duration > MAX_CONFIG_DURATION {
+        MAX_CONFIG_DURATION
+    } else {
+        duration
+    }
+}
+
+/// A periodic job's interval: capped, and a zero interval disables the job, as `None` does.
+/// A job cannot run every zero seconds: its `poll` asserts that the next run lies ahead.
+fn job_interval(interval: Option<Duration>) -> Option<Duration> {
+    let interval = cap_duration(interval?);
+    if interval.is_zero() {
+        None
+    } else {
+        Some(interval)
+    }
+}
+
 impl Config {
     /// Builds a new `Config` with the given protocol name.
     pub fn new(protocol_name: StreamProtocol) -> Self {
@@ -293,11 +320,11 @@ impl Config {
     /// interval, to avoid premature expiration of records. The default is 36
     /// hours.
     ///
-    /// `None` means records never expire.
+    /// `None` means records never expire. A TTL above 100 years is capped to it.
     ///
     /// Does not apply to provider records.
     pub fn set_record_ttl(&mut self, record_ttl: Option<Duration>) -> &mut Self {
-        self.record_ttl = record_ttl;
+        self.record_ttl = record_ttl.map(cap_duration);
         self
     }
 
@@ -324,11 +351,12 @@ impl Config {
     /// interval, to ensure persistence between re-publications. The default
     /// is 1 hour.
     ///
-    /// `None` means that stored records are never re-replicated.
+    /// `None` means that stored records are never re-replicated, and so does a zero interval.
+    /// An interval above 100 years is capped to it.
     ///
     /// Does not apply to provider records.
     pub fn set_replication_interval(&mut self, interval: Option<Duration>) -> &mut Self {
-        self.record_replication_interval = interval;
+        self.record_replication_interval = job_interval(interval);
         self
     }
 
@@ -342,21 +370,23 @@ impl Config {
     /// This interval should be significantly shorter than the record TTL, to
     /// ensure records do not expire prematurely. The default is 24 hours.
     ///
-    /// `None` means that stored records are never automatically re-published.
+    /// `None` means that stored records are never automatically re-published, and so does a
+    /// zero interval. An interval above 100 years is capped to it.
     ///
     /// Does not apply to provider records.
     pub fn set_publication_interval(&mut self, interval: Option<Duration>) -> &mut Self {
-        self.record_publication_interval = interval;
+        self.record_publication_interval = job_interval(interval);
         self
     }
 
     /// Sets the TTL for provider records.
     ///
-    /// `None` means that stored provider records never expire.
+    /// `None` means that stored provider records never expire. A TTL above 100 years is
+    /// capped to it.
     ///
     /// Must be significantly larger than the provider publication interval.
     pub fn set_provider_record_ttl(&mut self, ttl: Option<Duration>) -> &mut Self {
-        self.provider_record_ttl = ttl;
+        self.provider_record_ttl = ttl.map(cap_duration);
         self
     }
 
@@ -364,11 +394,12 @@ impl Config {
     /// by the local node are re-published.
     ///
     /// `None` means that stored provider records are never automatically
-    /// re-published.
+    /// re-published, and so does a zero interval. An interval above 100 years is capped to
+    /// it.
     ///
     /// Must be significantly less than the provider record TTL.
     pub fn set_provider_publication_interval(&mut self, interval: Option<Duration>) -> &mut Self {
-        self.provider_publication_interval = interval;
+        self.provider_publication_interval = job_interval(interval);
         self
     }
 
@@ -431,8 +462,10 @@ impl Config {
     /// least-recently (dis)connected node.
     ///
     /// * Default to `60` s.
+    /// * A timeout above 100 years is capped to it.
     pub fn set_kbucket_pending_timeout(&mut self, timeout: Duration) -> &mut Self {
-        self.kbucket_config.set_pending_timeout(timeout);
+        self.kbucket_config
+            .set_pending_timeout(cap_duration(timeout));
         self
     }
 
```

</details>

### Version

rust-libp2p `master` 7105dc9 (2026-12-11), `libp2p-kad` 0.50.0 (unreleased). The code quoted above is the same
in the released `libp2p-kad` 0.49.0.

### Would you like to work on fixing this bug?

Yes
