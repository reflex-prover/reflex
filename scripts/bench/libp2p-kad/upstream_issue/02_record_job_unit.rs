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
