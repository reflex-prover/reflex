# kad: the record job acts on a stale snapshot: a fresh record is deleted, a replaced or removed record is published

### Summary

`PutRecordJob` takes a snapshot of the store's records when a run starts and hands them out one per poll.
When the background jobs' query budget is used up, the rest of the snapshot waits, and the store can change
in the meantime. When a copy's turn comes, the job acts on the copy, not on the record stored now. If the
copy has expired, the job removes the key, and with it a fresh record stored under the key after the snapshot
(case 1). If the copy is live, the job hands it out for publication although the record was replaced or
removed since (case 2). A peer that receives the copy stores it, so the old value replaces the new one there.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying
rust-libp2p's Kademlia behaviour against a model of the libp2p Kademlia DHT specification and the Kademlia paper
with [Verus](https://github.com/verus-lang/verus), and the verifier could not prove, for this code path, that a
key the record job removes holds an expired record (case 1), nor that a record the job hands out for publication
is the record stored under its key (case 2). The tests below reproduce the behaviour on master.

**Verified version.** The verified port of libp2p-kad and its proof are public in [ReFlex](https://github.com/reflex-prover/reflex): [`src/ports/kad`](https://github.com/reflex-prover/reflex/tree/main/src/ports/kad), with a [summary of what is proved and what is trusted](https://github.com/reflex-prover/reflex/blob/main/docs/ghost-log/libp2p/verification-summary.md) and [the record of the verified fixes](https://github.com/reflex-prover/reflex/blob/main/docs/ghost-log/libp2p/fixes.md). The method is described in [the paper](https://arxiv.org/abs/2612.17672).

**LLM disclosure:** LLM tools helped us write the proof annotations, the tests and this text. The finding comes
from the verification.

**Where.** `protocols/kad/src/jobs.rs`, `PutRecordJob::poll` (lines 238–245 on master 7105dc9; the same in
libp2p-kad 0.49.0):

```rust
        if let PeriodicJobState::Running(records) = &mut self.inner.state {
            for r in records {
                if r.is_expired(now) {
                    store.remove(&r.key)
                } else {
                    return Poll::Ready(r);
                }
            }
```

`records` holds copies taken from `store.records()` when the run started (lines 209–226). `Behaviour::poll`
asks the job for at most `JOBS_MAX_NEW_QUERIES` (10) records per poll, and for none while
`JOBS_MAX_QUERIES` (100) queries are in the pool, counting the application's queries
(`protocols/kad/src/behaviour.rs`, lines 2556 and 2572–2589). A run in which the budget runs out therefore
waits for queries to finish, and its remaining copies get older.

The module documentation (`jobs.rs`, lines 52–54): "Furthermore, these jobs perform double-duty by removing
expired records from the `RecordStore` on every run. Expired records are never emitted by the jobs." In case
1 the record removed has not expired. `Behaviour::remove_record` (`behaviour.rs`, lines 941–943): "This is a
_local_ operation. However, it also has the effect that the record will no longer be periodically
re-published, allowing the record to eventually expire throughout the DHT." In case 2 the job publishes the
removed record once more if a run holding its copy is in progress. The snapshot itself is documented
(`jobs.rs`, lines 56–60, about its memory cost); acting on stale copies is not. A receiving node overwrites
its stored record with whatever arrives (`behaviour.rs`, lines 1880–1887: "both are always overridden").

**Scenario.**
- Case 1. A replication or publication run starts and snapshots the store; one copy is close to its expiry.
  The jobs' query budget is used up, so the copy waits. A fresh record arrives under the same key (a
  republication by its publisher, or a local `put_record`). The old copy expires. When its turn comes, the
  job calls `store.remove(key)`, which removes the fresh record.
- Case 2. A run starts and snapshots the store. The budget is used up, so some copies wait. The application
  replaces a record (`put_record`, which publishes the new value at once) or removes it (`remove_record`).
  When capacity frees, the job publishes the waiting copy: the old value reaches the closest peers after the
  new one and replaces it there, or a removed record is published again.

**Reproduction.** Three unit tests put the job into the state `poll` reaches after `check_ready` (running,
with a snapshot of the store), change the store, and poll once:
- Case 1: the snapshot holds a copy that expires at `now`. A fresh record (expires in 60 s) is stored under
  the same key. The poll must leave the fresh record in the store.
- Case 2, replaced: the snapshot holds a live copy with value `[1]`. The record is replaced with value
  `[2]`. The poll must not hand out the copy.
- Case 2, removed: the snapshot holds the node's own record. The record is removed, as `remove_record`
  does. The poll must not hand out the copy.

A fourth test shows case 2 through the public API, with three in-memory swarms:
1. X holds 11 records, and 90 `put_record_to` queries to a peer Z that is never polled leave the jobs a
   budget of 10.
2. X's replication run snapshots the 11 records. It starts 9 publications (the bootstrap that `add_address`
   starts takes the tenth slot), and 2 copies wait in the snapshot.
3. X replaces every record with `put_record`, which publishes the new value at once.
4. Once queries finish, the job publishes the 2 waiting copies. Y must end up with the new value for those 2
   keys.

The tests assert the correct behaviour: all four fail on master 7105dc9 (output below) and pass with the patch
below. The swarm test depends on timing (it takes about 6 s). On master the 2 keys left in the snapshot ended
with the old value at Y in 6 of 6 runs; with the patch they ended with the new value in 6 of 6 runs. For the 9
publications started before the replacement, the result is a race between that publication and
`put_record`'s: Y kept the old value for 1 or 2 of the 9 keys on master, and for 0 to 2 with the patch. A
query carries its record by value from the moment it starts (`behaviour.rs`, lines 1312–1323), so those 9 are
not the snapshot's doing, the test does not assert on them, and the patch leaves them alone.

To run them, append the module to `protocols/kad/src/jobs.rs` (the job types are `pub(crate)` and the tests
set the running state directly) and the swarm test to `protocols/kad/src/behaviour/test.rs`, then run
`cargo test -p libp2p-kad --lib repro_ -- --nocapture`.

<details><summary>Unit tests (jobs.rs)</summary>

```rust
#[cfg(test)]
mod repro {
    use std::task::{Context, Waker};

    use super::*;
    use crate::record::store::MemoryStore;

    /// A record job in the middle of a run: it has taken its snapshot of the store and works
    /// through it, one record per poll, as `PutRecordJob::poll` does after `check_ready`.
    fn running_record_job(local: PeerId, store: &MemoryStore) -> PutRecordJob {
        let snapshot = store.records().map(|r| r.into_owned()).collect::<Vec<_>>();
        let mut job = PutRecordJob::new(local, Duration::from_secs(60), None, None);
        job.inner.state = PeriodicJobState::Running(snapshot.into_iter());
        job
    }

    /// Case 1: the snapshot copy has expired, but a fresh record was stored under the key after
    /// the snapshot was taken. The job must not remove the fresh record.
    #[test]
    fn repro_expired_snapshot_copy_keeps_the_fresh_record() {
        let local = PeerId::random();
        let now = Instant::now();
        let key = record::Key::new(&b"snapshot");
        let mut store = MemoryStore::new(local);
        let mut old = Record::new(key.clone(), vec![1]);
        old.expires = Some(now);
        store.put(old).unwrap();
        let mut job = running_record_job(local, &store);
        let mut fresh = Record::new(key.clone(), vec![2]);
        fresh.expires = Some(now + Duration::from_secs(60));
        store.put(fresh).unwrap();

        let mut cx = Context::from_waker(Waker::noop());
        let polled = job.poll(&mut cx, &mut store, now);
        let survives = store.get(&key).is_some();
        println!(
            "observed: case 1: the snapshot copy expired, a fresh record (expires in 60 s) was stored under the key after the snapshot: poll ready = {}, fresh record still stored = {}",
            polled.is_ready(),
            survives
        );
        assert!(survives, "a record that has not expired is not removed");
    }

    /// Case 2: the record was replaced after the snapshot was taken. The job must not hand out
    /// the snapshot copy, with the old value, for publication.
    #[test]
    fn repro_replaced_record_is_not_published_with_the_old_value() {
        let local = PeerId::random();
        let now = Instant::now();
        let key = record::Key::new(&b"snapshot");
        let mut store = MemoryStore::new(local);
        let mut old = Record::new(key.clone(), vec![1]);
        old.expires = Some(now + Duration::from_secs(60));
        store.put(old).unwrap();
        let mut job = running_record_job(local, &store);
        let mut newer = Record::new(key.clone(), vec![2]);
        newer.expires = Some(now + Duration::from_secs(60));
        store.put(newer).unwrap();

        let mut cx = Context::from_waker(Waker::noop());
        let handed_out = match job.poll(&mut cx, &mut store, now) {
            Poll::Ready(r) => Some(r.value),
            Poll::Pending => None,
        };
        println!(
            "observed: case 2: the record was replaced after the snapshot (the store holds value {:?}): the job handed out value {:?} for publication",
            store.get(&key).unwrap().value,
            handed_out
        );
        assert_eq!(handed_out, None, "a record no longer stored is not published");
    }

    /// Case 2, removal: the local node published the record, and the application removed it
    /// after the snapshot was taken (`Behaviour::remove_record` calls `store.remove`). The job
    /// must not hand out the snapshot copy for publication.
    #[test]
    fn repro_removed_record_is_not_published() {
        let local = PeerId::random();
        let now = Instant::now();
        let key = record::Key::new(&b"snapshot");
        let mut store = MemoryStore::new(local);
        let mut rec = Record::new(key.clone(), vec![1]);
        rec.publisher = Some(local);
        store.put(rec).unwrap();
        let mut job = running_record_job(local, &store);
        store.remove(&key);

        let mut cx = Context::from_waker(Waker::noop());
        let handed_out = match job.poll(&mut cx, &mut store, now) {
            Poll::Ready(r) => Some(r.value),
            Poll::Pending => None,
        };
        println!(
            "observed: case 2: the record was removed after the snapshot (stored = {}): the job handed out value {:?} for publication",
            store.get(&key).is_some(),
            handed_out
        );
        assert_eq!(handed_out, None, "a record no longer stored is not published");
    }
}
```

</details>

<details><summary>Swarm test (behaviour/test.rs)</summary>

```rust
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
```

</details>

**Impact.**
- Who can trigger it: the local application (`put_record`, `remove_record`, `store_mut()`), or any peer
  whose PUT_VALUE is stored (the default `StoreInserts::Unfiltered`), while a run is in progress.
- When the window is long: with fewer records than the jobs' budget and few queries in the pool, a run hands
  out its whole snapshot within a few polls, and the window is close to zero. It stays open once the pool
  holds 100 queries: the application's own queries, or the job's own publications on a node with more
  records than the budget, each a lookup followed by PUT_VALUEs with `Quorum::All`. The remaining copies
  then wait until queries finish, which can take up to the query timeout (60 s by default).
- Which records: under the default configuration a replication run (every hour) holds the records the node
  stores for others. The node's own records are in the snapshot only during a publication run, every 22 hours
  (`jobs.rs`, line 213).
- Case 1 also needs the copy to expire while it waits, and a fresh record to arrive in the same window. A
  record whose publisher republishes it (every 22 hours, TTL 48 hours) never comes close to expiring. The case
  needs a record with a short explicit expiry that the application refreshes, or a publisher that returns
  after its record lapsed. The fresh record is deleted locally. If it is the node's own record, the node
  stops republishing it and no longer finds it in its own store. A record held for others is restored by the
  next replication from another peer.
- Case 2: a peer that receives the stale copy after the new value stores the old value and serves it, and
  replicates it to the other closest peers. For the node's own records, the next publication of the stored
  value is in the next publication run.
- No crash. We did not measure how often the window occurs on the public DHT.

**Related.**
- [#4817](https://github.com/libp2p/rust-libp2p/issues/4817) (open) asks for a store API that does not
  collect all records into memory at once. The alternative fix below snapshots keys only.
- [#2140](https://github.com/libp2p/rust-libp2p/issues/2140): there is no record validation or selection, so
  a node stores the last value it receives.

### Expected behavior

- The record job removes a key only if the record stored under it now has expired.
- The record job publishes a record only if it is still the record stored under its key: a record replaced
  since the run started is not published with its old value, and a removed record is not published.

### Actual behavior

- Case 1: the job removes the key because its snapshot copy expired, and the fresh record stored under the
  key is deleted.
- Case 2: the job publishes the snapshot copy. A replaced record goes out with its old value after the new
  one, and the receiving peer stores the old value; a removed record is published again.

### Relevant log output

Master 7105dc9, rustc 1.98.1, `cargo test -p libp2p-kad --lib repro_ -- --nocapture --test-threads 1`:

```
running 4 tests
test behaviour::test::repro_stale_copy_does_not_overwrite_the_new_value_at_the_peer ... observed: X replaced all 11 records with put_record (X stores the new value = true); Y stores, for the 9 keys whose publication had started: old = 1, new = 8; for the 2 keys left in the job's snapshot: old = 2, new = 0
thread 'behaviour::test::repro_stale_copy_does_not_overwrite_the_new_value_at_the_peer' (3947865) panicked at protocols/kad/src/behaviour/test.rs:1804:5:
assertion `left == right` failed: Y stores the old value for a key X replaced before the job published it
  left: 2
 right: 0
FAILED
test jobs::repro::repro_expired_snapshot_copy_keeps_the_fresh_record ... observed: case 1: the snapshot copy expired, a fresh record (expires in 60 s) was stored under the key after the snapshot: poll ready = false, fresh record still stored = false
thread 'jobs::repro::repro_expired_snapshot_copy_keeps_the_fresh_record' (3949555) panicked at protocols/kad/src/jobs.rs:469:9:
a record that has not expired is not removed
FAILED
test jobs::repro::repro_removed_record_is_not_published ... observed: case 2: the record was removed after the snapshot (stored = false): the job handed out value Some([1]) for publication
thread 'jobs::repro::repro_removed_record_is_not_published' (3949556) panicked at protocols/kad/src/jobs.rs:526:9:
assertion `left == right` failed: a record no longer stored is not published
  left: Some([1])
 right: None
FAILED
test jobs::repro::repro_replaced_record_is_not_published_with_the_old_value ... observed: case 2: the record was replaced after the snapshot (the store holds value [2]): the job handed out value Some([1]) for publication
thread 'jobs::repro::repro_replaced_record_is_not_published_with_the_old_value' (3949557) panicked at protocols/kad/src/jobs.rs:498:9:
assertion `left == right` failed: a record no longer stored is not published
  left: Some([1])
 right: None
FAILED
test result: FAILED. 0 passed; 4 failed; 0 ignored; 0 measured; 73 filtered out; finished in 5.83s
```

### Possible Solution

**Fix.**
- The patch makes the record job check each copy against the store when the copy's turn comes. It removes
  the key only if the record stored under it has expired too (case 1). It hands out a copy only if the copy is
  still the stored record (case 2): the same value and publisher, with an expiry no later than the stored
  record's. In a publication run, a copy of a record without an expiry is given the record TTL's deadline
  while the stored record keeps none. A copy that fails its check is skipped, and the run goes on with the
  next one, as after an expired copy.
- An alternative, simpler fix: snapshot only the keys, and read each record from the store when its turn
  comes. A replaced record is then published with its new value, a removed one is skipped, and an expired one
  is removed as before. This also lowers the snapshot's memory (#4817). We tested this variant (the 73 library
  tests pass and the four tests pass, with the unit tests' helper changed to snapshot keys) on the master of
  2026-10-27, whose `protocols/kad/src` differs from 7105dc9 only in three one-line clean-ups. We did not
  re-run it on 7105dc9 and did not verify it in our port.
- Neither fix changes a publication that has already started; it carries the value it started with.

**Formally verified fix.** We implemented the repair in our Verus port, and Verus now proves two things. The
record job removes a key only when the record stored under it has expired. A record the job hands out for
publication is still the stored one (up to the record TTL given to a record without an expiry in a
publication run). The assumptions that stood in for these are gone. With the patch on master 7105dc9, the
crate's 73 library tests and the four tests above pass (77 passed): the fresh record stays stored (case 1),
the replaced and the removed records are not handed out (case 2), and in the swarm test Y stores the new value
for both keys left in the snapshot:

```
observed: X replaced all 11 records with put_record (X stores the new value = true); Y stores, for the 9 keys whose publication had started: old = 1, new = 8; for the 2 keys left in the job's snapshot: old = 0, new = 2
observed: case 1: the snapshot copy expired, a fresh record (expires in 60 s) was stored under the key after the snapshot: poll ready = false, fresh record still stored = true
observed: case 2: the record was removed after the snapshot (stored = false): the job handed out value None for publication
observed: case 2: the record was replaced after the snapshot (the store holds value [2]): the job handed out value None for publication
```

<details><summary>Patch against master 7105dc9</summary>

```diff
diff --git a/protocols/kad/src/jobs.rs b/protocols/kad/src/jobs.rs
index 21dfa45d..aecc10c6 100644
--- a/protocols/kad/src/jobs.rs
+++ b/protocols/kad/src/jobs.rs
@@ -58,6 +58,8 @@
 //! > for the worst case, it temporarily requires additional memory proportional
 //! > to the size of all stored records. As a job runs, the records are moved
 //! > out of the job to the consumer, where they can be dropped after being sent.
+//! > Since the store may change while a job runs, the record job checks each
+//! > record of its snapshot against the store again when the record's turn comes.
 
 use std::{
     collections::HashSet,
@@ -238,8 +240,14 @@ impl PutRecordJob {
         if let PeriodicJobState::Running(records) = &mut self.inner.state {
             for r in records {
                 if r.is_expired(now) {
-                    store.remove(&r.key)
-                } else {
+                    // Remove the key only if the record stored under it now has
+                    // expired too: a record stored after the snapshot stays.
+                    if store.get(&r.key).is_some_and(|cur| cur.is_expired(now)) {
+                        store.remove(&r.key)
+                    }
+                } else if is_still_stored(store, &r) {
+                    // Hand out the copy only if it is still the stored record: a
+                    // record replaced or removed since the snapshot is not sent.
                     return Poll::Ready(r);
                 }
             }
@@ -255,6 +263,22 @@ impl PutRecordJob {
     }
 }
 
+/// Whether `copy`, a record of the job's snapshot, is still the record stored under its key:
+/// the same value and publisher, and an expiry no later than the stored record's. (A publication
+/// run gives a copy without an expiry the configured record TTL, while the stored record keeps
+/// none.)
+fn is_still_stored<T: RecordStore>(store: &T, copy: &Record) -> bool {
+    store.get(&copy.key).is_some_and(|cur| {
+        cur.value == copy.value
+            && cur.publisher == copy.publisher
+            && match (copy.expires, cur.expires) {
+                (_, None) => true,
+                (None, Some(_)) => false,
+                (Some(copy_expires), Some(cur_expires)) => copy_expires <= cur_expires,
+            }
+    })
+}
+
 //////////////////////////////////////////////////////////////////////////////
 // AddProviderJob
```

</details>

### Version

rust-libp2p `master` 7105dc9 (2026-12-11), `libp2p-kad` 0.50.0 (unreleased). The code quoted above is the same
in the released `libp2p-kad` 0.49.0.

### Would you like to work on fixing this bug?

Yes
