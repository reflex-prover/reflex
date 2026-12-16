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
