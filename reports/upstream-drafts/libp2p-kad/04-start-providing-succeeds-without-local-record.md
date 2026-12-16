# kad: `start_providing` returns `Ok` when the key's provider list is full, but the node's own provider record is not stored

### Summary

`MemoryStore::add_provider` keeps at most `max_providers_per_key` providers per key (20 by default). When the
list is full it ignores a new provider and returns `Ok(())`. For the local node's own record, `start_providing`
then returns `Ok` and sends the first announcement, but the store holds no record of the node providing the
key. As a result the provider job never republishes it, `stop_providing` has nothing to remove, and the
node's replies to GET_PROVIDERS do not list it.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying
rust-libp2p's Kademlia behaviour against a model of the libp2p Kademlia DHT specification and the Kademlia paper
with [Verus](https://github.com/verus-lang/verus), and the verifier could not prove, for this code path, that
when `start_providing` returns `Ok` the store holds the node's own provider record for the key. The test below
reproduces the behaviour on master.

**Verified version.** The verified port of libp2p-kad and its proof are public in [ReFlex](https://github.com/reflex-prover/reflex): [`src/ports/kad`](https://github.com/reflex-prover/reflex/tree/main/src/ports/kad), with a [summary of what is proved and what is trusted](https://github.com/reflex-prover/reflex/blob/main/docs/ghost-log/libp2p/verification-summary.md) and [the record of the verified fixes](https://github.com/reflex-prover/reflex/blob/main/docs/ghost-log/libp2p/fixes.md). The method is described in [the paper](https://arxiv.org/abs/2612.17672).

**LLM disclosure:** LLM tools helped us write the proof annotations, the test and this text. The finding comes
from the verification.

**Where.** `protocols/kad/src/record/store/memory.rs`, `MemoryStore::add_provider` (lines 170–175 on master
7105dc9; the same in libp2p-kad 0.49.0):

```rust
        // If the providers list is full, we ignore the new provider.
        // This strategy can mitigate Sybil attacks, in which an attacker
        // floods the network with fake provider records.
        if providers.len() == self.config.max_providers_per_key {
            return Ok(());
        }
```

and `protocols/kad/src/behaviour.rs`, `Behaviour::start_providing` (lines 1034–1044), which takes the `Ok`
as the record having been stored:

```rust
        self.store.add_provider(record)?;
        let target = kbucket::Key::new(key.clone());
        let peers = self.kbuckets.closest_keys(&target);
        let context = AddProviderContext::Publish;
        let info = QueryInfo::AddProvider {
            context,
            key,
            phase: AddProviderPhase::GetClosestPeers,
        };
        let id = self.queries.add_iter_closest(target.clone(), peers, info);
        Ok(id)
```

`start_providing`'s documentation (lines 1007–1013): "Returns `Ok` if a provider record has been stored
locally, providing the `QueryId` of the initial query that announces the local node as a provider. The
publication of the provider records is periodically repeated as per the configured interval, to renew the
expiry and account for changes to the DHT topology. A provider record may be removed from local storage and
thus no longer re-published by calling [`Behaviour::stop_providing`]." The repeated publication reads
`RecordStore::provided`, "all stored provider records for which the node owning the store is itself the
provider" (`protocols/kad/src/record/store.rs`, lines 94–96), which has nothing for the key.

The trait does allow a store to keep only some provider records (`store.rs`, lines 84–89): "A record store
only needs to store a number of provider records for a key corresponding to the replication factor and
should store those records whose providers are closest to the key." That is what makes #5536's limit
legitimate for the records a node keeps for other providers. It does not cover the node's own record, which
`start_providing` documents as stored when it returns `Ok`. For another capacity limit the same function
already returns an error, which `start_providing` passes on: `Err(Error::MaxProvidedKeys)` when the store
holds `max_provided_keys` keys (`memory.rs`, lines 150–152).

**Scenario.**
1. The node's store already holds `max_providers_per_key` provider records of other peers for a key K (20 by
   default; the node is among the closest peers to a key that many peers provide).
2. The application calls `start_providing(K)`.
3. `add_provider` ignores the node's own record and returns `Ok(())`. `start_providing` returns `Ok(QueryId)`
   and the announcement query runs once.
4. The store's `provided()` has no entry for K: the provider job never republishes it, and `stop_providing(K)`
   finds nothing to remove.

**Reproduction.** A `MemoryStore` with one provider per key holds a remote peer's provider record for a key.
The local node calls `start_providing` for that key. The test asserts that an `Ok` means the node's own
provider record is stored (`provided()` has it). It fails on master 7105dc9 (output below) and passes with
the patch below.

To run it, append the test to `protocols/kad/src/behaviour/test.rs` and run
`cargo test -p libp2p-kad --lib repro_ -- --nocapture`.

<details><summary>Test</summary>

```rust
/// The key's provider list is full with a remote provider (one provider per key). The local
/// node calls `start_providing`. If it returns `Ok`, the store must hold the node's own provider
/// record for the key. The test asserts the correct behaviour, so it fails on master.
#[test]
fn repro_start_providing_ok_means_the_local_record_is_stored() {
    use crate::record::store::{MemoryStoreConfig, RecordStore};

    let local = PeerId::random();
    let key = Key::new(&b"provider-full");
    let config = MemoryStoreConfig {
        max_providers_per_key: 1,
        ..Default::default()
    };
    let mut store = MemoryStore::with_config(local, config);
    store
        .add_provider(ProviderRecord::new(key.clone(), PeerId::random(), Vec::new()))
        .unwrap();
    let mut node = Behaviour::with_config(local, store, Config::new(PROTOCOL_NAME));

    let started = node.start_providing(key.clone());
    let stored = node.store_mut().provided().any(|r| r.key == key);
    println!(
        "observed: the key's provider list is full (one remote provider): start_providing returned Ok = {}, the local node's own provider record is stored = {}",
        started.is_ok(),
        stored
    );
    assert!(
        started.is_err() || stored,
        "start_providing returned Ok, but the store holds no provider record of the local node"
    );
}
```

</details>

**Impact.**
- Who can trigger it: a local `start_providing` call, for a key whose list in the node's store already
  holds `max_providers_per_key` remote providers. Under the default configuration, that means 20 providers.
  A node holds that many when it is among the peers closest to a key with many providers. This is more
  likely in a small network where many nodes provide the same key, because there every node is among the 20
  closest to most keys.
- What happens: the application is told that the node provides the key. The first announcement goes out
  once. The provider job does not repeat it, so the records it placed expire after the provider record TTL
  (48 hours by default), and from then on the node is not found as a provider. `stop_providing` has no
  effect. The node's replies to other peers' GET_PROVIDERS do not list it.
- If the node's own list is full, the lists at the other closest peers are probably full too, and under the
  same policy they ignore the announcement. What this issue adds is the `Ok`, and that the node does not try
  again by itself when a place frees up (expired records are removed lazily, #5980).
- No crash. We did not measure how often this occurs on the public DHT.

**Related.**
- [#5536](https://github.com/libp2p/rust-libp2p/pull/5536) (merged) keeps old providers and ignores newcomers
  to a full list, against Sybil floods; its review discussed remote providers only. The fixes below keep that
  policy for remote records.
- [#5980](https://github.com/libp2p/rust-libp2p/pull/5980) (merged) removes expired provider records lazily.

### Expected behavior

When `start_providing` returns `Ok`, the store holds the node's own provider record for the key, as the
method's documentation says. Either the node's own record is always kept, or `start_providing` returns an
error when it cannot be.

### Actual behavior

With the key's provider list full, `start_providing` returns `Ok` and announces the node once, but the store
holds no provider record of the local node. The announcement is never repeated, and `stop_providing` has no
effect.

### Relevant log output

Master 7105dc9, rustc 1.98.1, `cargo test -p libp2p-kad --lib repro_ -- --nocapture --test-threads 1`:

```
running 1 test
test behaviour::test::repro_start_providing_ok_means_the_local_record_is_stored ... observed: the key's provider list is full (one remote provider): start_providing returned Ok = true, the local node's own provider record is stored = false
thread 'behaviour::test::repro_start_providing_ok_means_the_local_record_is_stored' (4030006) panicked at protocols/kad/src/behaviour/test.rs:1716:5:
start_providing returned Ok, but the store holds no provider record of the local node
FAILED
test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 73 filtered out; finished in 0.01s
```

### Possible Solution

**Fix.** There are two ways to make `start_providing`'s result match the store. The first keeps the API:
- Always keep the node's own record: it does not count against `max_providers_per_key`, and it is stored
  even when the remote providers fill the list. In `add_provider`'s full-list check:
  ```rust
  let local = self.local_key.preimage();
  if &record.provider != local
      && providers.iter().filter(|p| &p.provider != local).count()
          >= self.config.max_providers_per_key
  {
      return Ok(());
  }
  ```
  (The field's documentation would say that the node's own record is not counted.) `start_providing` keeps
  returning `Ok`, the node is republished and listed, and remote newcomers to a full list are still ignored.
  The Sybil argument does not apply to the node's own record: there is one per key, and the node wrote it.
  We tested this variant (the 73 library tests pass, and the record is stored, so the test above passes) on
  the master of 2026-10-27, whose `protocols/kad/src` differs from 7105dc9 only in three one-line clean-ups.
  We did not re-run it on 7105dc9 and did not verify it in our port.
- The patch below refuses the node's own record with a new `store::Error::MaxProvidersPerKey` when the list
  is full. Remote records at capacity are still ignored with `Ok`, and no existing entry is evicted.
  `start_providing` already passes the store's error on (`self.store.add_provider(record)?`), so the
  application learns that the node does not provide the key. `store::Error` is not `#[non_exhaustive]`, so
  the new variant is a breaking change for code that matches on it exhaustively (the next release on master,
  0.50.0, is a breaking one).

**Formally verified fix.** We implemented the patch's repair in our Verus port, and Verus now proves that
`MemoryStore::add_provider` meets the store contract "on `Ok`, the node's own provider record is stored",
and with it that `start_providing` returns `Ok` only when the node's own provider record for the key is
stored. The assumption that stood in for this (that the own record finds room in its key's list) is gone.
With the patch on master 7105dc9, the crate's 73 library tests and the test above pass (74 passed):
`start_providing` returns `Err(MaxProvidersPerKey)`, and no provider record is stored:

```
observed: the key's provider list is full (one remote provider): start_providing returned Ok = false, the local node's own provider record is stored = false
```

<details><summary>Patch against master 7105dc9</summary>

```diff
diff --git a/protocols/kad/src/record/store.rs b/protocols/kad/src/record/store.rs
index ee40f56..82dde16 100644
--- a/protocols/kad/src/record/store.rs
+++ b/protocols/kad/src/record/store.rs
@@ -45,6 +45,10 @@ pub enum Error {
     /// The store cannot store this value because it is too large.
     #[error("the value is too large to be stored")]
     ValueTooLarge,
+
+    /// The key's provider list is full and cannot take the local node's own provider record.
+    #[error("the key's provider list cannot hold the local provider")]
+    MaxProvidersPerKey,
 }
 
 /// Trait for types implementing a record store.
diff --git a/protocols/kad/src/record/store/memory.rs b/protocols/kad/src/record/store/memory.rs
index 074c49d..8a89d48 100644
--- a/protocols/kad/src/record/store/memory.rs
+++ b/protocols/kad/src/record/store/memory.rs
@@ -171,6 +171,12 @@ impl RecordStore for MemoryStore {
         // This strategy can mitigate Sybil attacks, in which an attacker
         // floods the network with fake provider records.
         if providers.len() == self.config.max_providers_per_key {
+            // The local node's own record is not ignored silently: `start_providing`
+            // would report success while the store keeps no record of the node
+            // providing the key.
+            if self.local_key.preimage() == &record.provider {
+                return Err(Error::MaxProvidersPerKey);
+            }
             return Ok(());
         }
```

</details>

### Version

rust-libp2p `master` 7105dc9 (2026-12-11), `libp2p-kad` 0.50.0 (unreleased). The code quoted above is the same
in the released `libp2p-kad` 0.49.0.

### Would you like to work on fixing this bug?

Yes
