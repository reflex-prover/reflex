//! Witnesses D1 and D2 (docs/ghost-log/delta-rs/findings.md).
//!
//! D1: an ambiguous create-only PUT of a commit entry.
//! object_store retries a request that got a 5xx, 429 or 408 response whatever its idempotency
//! (object_store 0.13.2, src/client/retry.rs:405-411; the `idempotent` flag only gates transport
//! timeouts, :435-441). When the first attempt of the create-only PUT of `_delta_log/<v>.json`
//! landed, the retry gets 412 and the caller receives `AlreadyExists` (aws/mod.rs:188-196,
//! gcp/client.rs:410, azure). `AmbiguousPut` gives exactly that answer: the inner store applies the
//! PUT, then the caller gets `AlreadyExists`. Optionally it pauses in between; a concurrent writer's
//! commit fits there in a real run (the retry's backoff and round trip).
//!
//! D3: no fault either. A full overwrite or a DELETE without a predicate loses the race for its version to an
//! OPTIMIZE that compacted the files it removes; `arm_before` only orders the two commits.
//!
//! D2: two writers race to create version 0. No fault is injected: `arm_before` only holds one
//! creator's PUT of v0 until the other has created the table, an ordinary interleaving.
//!
//! The scenarios use the commit API with explicit actions, so no data files exist; the claims are
//! about the table's file set, metadata, protocol and log. Run by run.sh against an unmodified
//! checkout, with this file copied in as the integration test `commit_witness`.
//!
//! With `DELTA_WITNESS_FIXED` set (run.sh `FIXED=1`), each test asserts the correct outcome instead:
//! the same scenarios are then the regression tests of the fixes (reports/upstream-drafts/delta-rs).

use std::collections::BTreeSet;
use std::fmt;
use std::sync::{Arc, Mutex};

use async_trait::async_trait;
use futures::stream::BoxStream;
use object_store::memory::InMemory;
use object_store::path::Path;
use object_store::{
    CopyOptions, GetOptions, GetResult, ListResult, MultipartUpload, ObjectMeta, ObjectStore,
    PutMode, PutMultipartOptions, PutOptions, PutPayload, PutResult, Result,
};
use tokio::sync::oneshot;
use url::Url;

use deltalake_core::kernel::transaction::{CommitBuilder, TableReference};
use deltalake_core::kernel::{Action, Add, DataType, PrimitiveType, Remove, StructField};
use deltalake_core::logstore::LogStoreRef;
use deltalake_core::operations::create::CreateBuilder;
use deltalake_core::protocol::{DeltaOperation, SaveMode};
use deltalake_core::{DeltaResult, DeltaTable, DeltaTableBuilder, TableProperty};

/// Hands control to the test between "the PUT landed" and "the caller gets its answer".
struct Pause {
    landed: oneshot::Sender<()>,
    resume: oneshot::Receiver<()>,
}

#[derive(Default)]
struct Armed {
    target: Option<Path>,
    pause: Option<Pause>,
    before: Option<(Path, Pause)>,
}

struct AmbiguousPut {
    inner: InMemory,
    armed: Mutex<Armed>,
}

impl AmbiguousPut {
    fn new() -> Self {
        Self {
            inner: InMemory::new(),
            armed: Mutex::new(Armed::default()),
        }
    }

    /// The next create-only PUT of version `v`'s commit entry lands and then reports `AlreadyExists`.
    fn arm(&self, v: u64, pause: Option<Pause>) {
        let mut armed = self.armed.lock().unwrap();
        armed.target = Some(commit_path(v));
        armed.pause = pause;
    }

    /// The next create-only PUT of version `v`'s commit entry waits before it reaches the store.
    fn arm_before(&self, v: u64, pause: Pause) {
        self.armed.lock().unwrap().before = Some((commit_path(v), pause));
    }
}

/// Assert the fixed behaviour (the regression tests) rather than the bug (the witnesses).
fn fixed() -> bool {
    std::env::var_os("DELTA_WITNESS_FIXED").is_some()
}

fn commit_path(v: u64) -> Path {
    Path::from(format!("_delta_log/{v:020}.json"))
}

impl fmt::Display for AmbiguousPut {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "AmbiguousPut({})", self.inner)
    }
}

impl fmt::Debug for AmbiguousPut {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "AmbiguousPut")
    }
}

#[async_trait]
impl ObjectStore for AmbiguousPut {
    async fn put_opts(
        &self,
        location: &Path,
        payload: PutPayload,
        opts: PutOptions,
    ) -> Result<PutResult> {
        let before = {
            let mut armed = self.armed.lock().unwrap();
            match armed.before.take() {
                Some((p, pause)) if matches!(opts.mode, PutMode::Create) && &p == location => {
                    Some(pause)
                }
                other => {
                    armed.before = other;
                    None
                }
            }
        };
        if let Some(p) = before {
            eprintln!("  [store] create-only PUT of {location} held before it reaches the store");
            let _ = p.landed.send(());
            let _ = p.resume.await;
            return self.inner.put_opts(location, payload, opts).await;
        }
        let pause = {
            let mut armed = self.armed.lock().unwrap();
            if matches!(opts.mode, PutMode::Create) && armed.target.as_ref() == Some(location) {
                armed.target = None;
                Some(armed.pause.take())
            } else {
                None
            }
        };
        let landed = self.inner.put_opts(location, payload, opts).await;
        let Some(pause) = pause else {
            return landed;
        };
        landed?;
        eprintln!("  [store] create-only PUT of {location} landed; the caller will see AlreadyExists");
        if let Some(p) = pause {
            let _ = p.landed.send(());
            let _ = p.resume.await;
        }
        Err(object_store::Error::AlreadyExists {
            path: location.to_string(),
            source: "the retried create-only PUT got 412 Precondition Failed".into(),
        })
    }

    async fn put_multipart_opts(
        &self,
        location: &Path,
        opts: PutMultipartOptions,
    ) -> Result<Box<dyn MultipartUpload>> {
        self.inner.put_multipart_opts(location, opts).await
    }

    async fn get_opts(&self, location: &Path, options: GetOptions) -> Result<GetResult> {
        self.inner.get_opts(location, options).await
    }

    fn delete_stream(
        &self,
        locations: BoxStream<'static, Result<Path>>,
    ) -> BoxStream<'static, Result<Path>> {
        self.inner.delete_stream(locations)
    }

    fn list(&self, prefix: Option<&Path>) -> BoxStream<'static, Result<ObjectMeta>> {
        self.inner.list(prefix)
    }

    async fn list_with_delimiter(&self, prefix: Option<&Path>) -> Result<ListResult> {
        self.inner.list_with_delimiter(prefix).await
    }

    async fn copy_opts(&self, from: &Path, to: &Path, options: CopyOptions) -> Result<()> {
        self.inner.copy_opts(from, to, options).await
    }
}

fn add(path: &str) -> Action {
    Action::Add(Add {
        path: path.into(),
        size: 100,
        modification_time: 1,
        data_change: true,
        ..Default::default()
    })
}

fn add_compacted(path: &str) -> Action {
    Action::Add(Add {
        path: path.into(),
        size: 300,
        modification_time: 1,
        data_change: false,
        ..Default::default()
    })
}

fn remove(path: &str, data_change: bool) -> Action {
    Action::Remove(Remove {
        path: path.into(),
        data_change,
        deletion_timestamp: Some(1),
        ..Default::default()
    })
}

fn append() -> DeltaOperation {
    DeltaOperation::Write {
        mode: SaveMode::Append,
        partition_by: None,
        predicate: None,
    }
}

fn storage() -> (Arc<AmbiguousPut>, LogStoreRef) {
    let store = Arc::new(AmbiguousPut::new());
    let url = Url::parse("memory:///").unwrap();
    let log_store = DeltaTableBuilder::from_url(url.clone())
        .unwrap()
        .with_storage_backend(store.clone(), url)
        .build_storage()
        .unwrap();
    (store, log_store)
}

async fn setup() -> (Arc<AmbiguousPut>, LogStoreRef) {
    let (store, log_store) = storage();
    CreateBuilder::new()
        .with_log_store(log_store.clone())
        .with_columns([StructField::new(
            "id",
            DataType::Primitive(PrimitiveType::Long),
            true,
        )])
        .await
        .unwrap();
    (store, log_store)
}

async fn load(log_store: &LogStoreRef) -> DeltaTable {
    let mut table = DeltaTable::new(log_store.clone());
    table.load().await.unwrap();
    table
}

async fn commit(table: &DeltaTable, actions: Vec<Action>, op: DeltaOperation) -> DeltaResult<u64> {
    let read = table.snapshot().ok().map(|s| s as &dyn TableReference);
    let done = CommitBuilder::default()
        .with_actions(actions)
        .build(read, table.log_store(), op)
        .await?;
    Ok(done.version())
}

/// The files live in the latest snapshot.
async fn live_files(log_store: &LogStoreRef) -> BTreeSet<String> {
    let table = load(log_store).await;
    table
        .snapshot()
        .unwrap()
        .log_data()
        .into_iter()
        .map(|f| f.path().to_string())
        .collect()
}

/// For each version, the operation and the add/remove paths of its entry.
async fn dump_log(log_store: &LogStoreRef) -> Vec<(u64, String, Vec<String>, Vec<String>)> {
    let latest = log_store.get_latest_version(0).await.unwrap();
    let mut out = Vec::new();
    for v in 0..=latest {
        let bytes = log_store.read_commit_entry(v).await.unwrap().unwrap();
        let (mut op, mut adds, mut removes) = (String::new(), Vec::new(), Vec::new());
        for line in std::str::from_utf8(&bytes).unwrap().lines() {
            let j: serde_json::Value = serde_json::from_str(line).unwrap();
            if let Some(o) = j["commitInfo"]["operation"].as_str() {
                op = o.to_string();
            }
            if let Some(p) = j["add"]["path"].as_str() {
                adds.push(p.to_string());
            }
            if let Some(p) = j["remove"]["path"].as_str() {
                removes.push(p.to_string());
            }
        }
        eprintln!("  log v{v}: {op:<8} add {adds:?} remove {removes:?}");
        out.push((v, op, adds, removes));
    }
    out
}

fn versions_adding(log: &[(u64, String, Vec<String>, Vec<String>)], path: &str) -> Vec<u64> {
    log.iter()
        .filter(|(_, _, adds, _)| adds.iter().any(|a| a == path))
        .map(|(v, ..)| *v)
        .collect()
}

fn paused() -> (Pause, oneshot::Receiver<()>, oneshot::Sender<()>) {
    let (landed_tx, landed_rx) = oneshot::channel();
    let (resume_tx, resume_rx) = oneshot::channel();
    (
        Pause {
            landed: landed_tx,
            resume: resume_rx,
        },
        landed_rx,
        resume_tx,
    )
}

/// W1. No concurrency. A blind append's PUT of v1 lands, the answer is AlreadyExists, the loop
/// checks the append against its own commit, finds no conflict and commits the same add again
/// as v2. The writer is told "committed at v2"; the log holds the transaction twice.
#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn d1_w1_blind_append_commits_twice() {
    let (store, log_store) = setup().await;
    let a = load(&log_store).await;
    store.arm(1, None);
    let reported = commit(&a, vec![add("f.parquet")], append()).await;
    eprintln!("  writer A was told: {reported:?}");
    let log = dump_log(&log_store).await;
    let holding = versions_adding(&log, "f.parquet");
    eprintln!("WITNESS D1-W1: one append, reported {reported:?}, its add is in versions {holding:?}");
    if fixed() {
        assert_eq!(reported.unwrap(), 1);
        assert_eq!(holding, vec![1]);
    } else {
        assert_eq!(reported.unwrap(), 2);
        assert_eq!(holding, vec![1, 2]);
    }
}

/// W2. Append vs OPTIMIZE. A's PUT of v3 lands. Before A's retry, an OPTIMIZE that read v3
/// compacts g1, g2 and A's f into c (v4; data_change = false). A's loop checks v3 (its own) and
/// v4: optimize's removes have data_change = false, so the read-file check ignores them, and A,
/// a blind append, does not conflict with c. A commits f again at v5. The live set then holds c,
/// which contains f's rows, and f: f's rows are in the table twice.
#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn d1_w2_append_vs_optimize_duplicates_rows() {
    let (store, log_store) = setup().await;
    let setup_t = load(&log_store).await;
    commit(&setup_t, vec![add("g1.parquet")], append()).await.unwrap();
    let setup_t = load(&log_store).await;
    commit(&setup_t, vec![add("g2.parquet")], append()).await.unwrap();

    let a = load(&log_store).await;
    let (pause, landed, resume) = paused();
    store.arm(3, Some(pause));
    let writer_a =
        tokio::spawn(async move { commit(&a, vec![add("f.parquet")], append()).await });
    landed.await.unwrap();

    let b = load(&log_store).await;
    let b_version = commit(
        &b,
        vec![
            remove("g1.parquet", false),
            remove("g2.parquet", false),
            remove("f.parquet", false),
            add_compacted("c.parquet"),
        ],
        DeltaOperation::Optimize {
            predicate: None,
            target_size: 1 << 20,
        },
    )
    .await
    .unwrap();
    eprintln!("  optimize B committed at v{b_version}");
    resume.send(()).unwrap();

    let reported = writer_a.await.unwrap();
    eprintln!("  writer A was told: {reported:?}");
    let log = dump_log(&log_store).await;
    let live = live_files(&log_store).await;
    eprintln!("WITNESS D1-W2: live files {live:?} (c holds f's rows; f is live again)");
    if fixed() {
        assert_eq!(reported.unwrap(), 3);
        assert_eq!(versions_adding(&log, "f.parquet"), vec![3]);
        assert!(live.contains("c.parquet") && !live.contains("f.parquet"));
    } else {
        assert_eq!(reported.unwrap(), 5);
        assert_eq!(versions_adding(&log, "f.parquet"), vec![3, 5]);
        assert!(live.contains("c.parquet") && live.contains("f.parquet"));
    }
}

/// W3. Append vs DELETE. A's PUT of v2 lands. Before A's retry, a DELETE that read v2 rewrites f
/// without the deleted rows (remove f, add f2; v3). A read v1, whose files are {g1}, so the
/// removal of f does not touch A's read set; A commits f again at v4. The deleted rows are back.
#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn d1_w3_append_vs_delete_resurrects_rows() {
    let (store, log_store) = setup().await;
    let setup_t = load(&log_store).await;
    commit(&setup_t, vec![add("g1.parquet")], append()).await.unwrap();

    let a = load(&log_store).await;
    let (pause, landed, resume) = paused();
    store.arm(2, Some(pause));
    let writer_a =
        tokio::spawn(async move { commit(&a, vec![add("f.parquet")], append()).await });
    landed.await.unwrap();

    let b = load(&log_store).await;
    let b_version = commit(
        &b,
        vec![remove("f.parquet", true), add("f2.parquet")],
        DeltaOperation::Delete {
            predicate: Some("id >= 100".into()),
        },
    )
    .await
    .unwrap();
    eprintln!("  delete B committed at v{b_version}");
    resume.send(()).unwrap();

    let reported = writer_a.await.unwrap();
    eprintln!("  writer A was told: {reported:?}");
    let log = dump_log(&log_store).await;
    let live = live_files(&log_store).await;
    eprintln!("WITNESS D1-W3: live files {live:?} (f2 is f without the deleted rows; f is live again)");
    if fixed() {
        assert_eq!(reported.unwrap(), 2);
        assert_eq!(versions_adding(&log, "f.parquet"), vec![2]);
        assert!(live.contains("f2.parquet") && !live.contains("f.parquet"));
    } else {
        assert_eq!(reported.unwrap(), 4);
        assert_eq!(versions_adding(&log, "f.parquet"), vec![2, 4]);
        assert!(live.contains("f2.parquet") && live.contains("f.parquet"));
    }
}

/// W4. A DELETE whose PUT of v2 lands is checked against its own commit, conflicts with its own
/// remove, and is reported as a commit conflict. The table has nevertheless changed.
#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn d1_w4_landed_delete_reported_as_conflict() {
    let (store, log_store) = setup().await;
    let setup_t = load(&log_store).await;
    commit(&setup_t, vec![add("g1.parquet")], append()).await.unwrap();

    let a = load(&log_store).await;
    store.arm(2, None);
    let reported = commit(
        &a,
        vec![remove("g1.parquet", true)],
        DeltaOperation::Delete {
            predicate: Some("id >= 0".into()),
        },
    )
    .await;
    eprintln!("  writer A was told: {reported:?}");
    let log = dump_log(&log_store).await;
    let live = live_files(&log_store).await;
    eprintln!("WITNESS D1-W4: reported {reported:?}; v2 = {:?}; live files {live:?}", log[2]);
    if fixed() {
        assert_eq!(reported.unwrap(), 2);
    } else {
        assert!(reported.is_err());
    }
    assert_eq!(log[2].3, vec!["g1.parquet".to_string()]);
    assert!(live.is_empty());
}

fn long(name: &str) -> StructField {
    StructField::new(name, DataType::Primitive(PrimitiveType::Long), true)
}

fn string(name: &str) -> StructField {
    StructField::new(name, DataType::Primitive(PrimitiveType::String), true)
}

/// (table id, columns, `delta.appendOnly`, protocol reader/writer versions)
fn describe(table: &DeltaTable) -> (String, Vec<String>, Option<String>, (i32, i32)) {
    let s = table.snapshot().unwrap();
    let cols = s.schema().fields().map(|f| f.name().to_string()).collect();
    (
        s.metadata().id().to_string(),
        cols,
        s.metadata().configuration().get("delta.appendOnly").cloned(),
        (
            s.protocol().min_reader_version(),
            s.protocol().min_writer_version(),
        ),
    )
}

/// W5. "Create if not exists" (SaveMode::Ignore) from two writers, as at a pipeline's start. A
/// checks the location (no table) and its PUT of v0 is held. B creates the table with its own
/// schema and `delta.appendOnly = true`, and appends g1 (v1). A's PUT of v0 then gets
/// AlreadyExists, a genuine one. The loop loads the latest snapshot, checks nothing against v0 or
/// v1, and commits A's Protocol and Metadata at v2. Expected: A returns B's table untouched.
/// Observed: A returns Ok, and the table's id and schema are now A's and it is no longer
/// append-only, with B's file g1 (written under B's schema) live.
#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn d2_w5_create_if_not_exists_replaces_table_metadata() {
    let (store, log_store) = storage();
    let (pause, reached, resume) = paused();
    store.arm_before(0, pause);
    let ls_a = log_store.clone();
    let creator_a = tokio::spawn(async move {
        CreateBuilder::new()
            .with_log_store(ls_a)
            .with_columns([long("id")])
            .with_save_mode(SaveMode::Ignore)
            .await
    });
    reached.await.unwrap();

    let b = CreateBuilder::new()
        .with_log_store(log_store.clone())
        .with_columns([string("name"), long("value")])
        .with_configuration_property(TableProperty::AppendOnly, Some("true"))
        .with_save_mode(SaveMode::Ignore)
        .await
        .unwrap();
    let before = describe(&b);
    commit(&b, vec![add("g1.parquet")], append()).await.unwrap();
    eprintln!("  B created the table and appended g1: (id, columns, appendOnly, protocol) = {before:?}");
    resume.send(()).unwrap();

    let a = creator_a.await.unwrap();
    eprintln!("  creator A was told: {:?}", a.as_ref().map(|t| t.version()));
    dump_log(&log_store).await;
    let after = describe(&load(&log_store).await);
    let live = live_files(&log_store).await;
    eprintln!("WITNESS D2-W5: table was {before:?}, is now {after:?}; live files {live:?}");
    if fixed() {
        assert!(a.is_err(), "the creator that lost the race reports a conflict");
        assert_eq!(before, after, "table unchanged");
        assert!(live.contains("g1.parquet"));
        return;
    }
    assert!(a.is_ok());
    assert_ne!(before.0, after.0, "table id changed");
    assert_eq!(after.1, vec!["id".to_string()]);
    assert_eq!(before.2.as_deref(), Some("true"));
    assert_eq!(after.2, None, "appendOnly dropped");
    assert!(live.contains("g1.parquet"));
}

/// W6. SaveMode::ErrorIfExists: the creator that loses the race for v0 must fail with "table
/// already exists". It succeeds and commits its own table definition at v1.
#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn d2_w6_error_if_exists_succeeds_after_losing_the_race() {
    let (store, log_store) = storage();
    let (pause, reached, resume) = paused();
    store.arm_before(0, pause);
    let ls_a = log_store.clone();
    let creator_a = tokio::spawn(async move {
        CreateBuilder::new()
            .with_log_store(ls_a)
            .with_columns([long("id")])
            .with_save_mode(SaveMode::ErrorIfExists)
            .await
    });
    reached.await.unwrap();
    CreateBuilder::new()
        .with_log_store(log_store.clone())
        .with_columns([string("name")])
        .with_save_mode(SaveMode::ErrorIfExists)
        .await
        .unwrap();
    resume.send(()).unwrap();

    let a = creator_a.await.unwrap();
    eprintln!("  creator A was told: {:?}", a.as_ref().map(|t| t.version()));
    let log = dump_log(&log_store).await;
    eprintln!("WITNESS D2-W6: ErrorIfExists returned {:?}; the log has {} versions", a.as_ref().map(|t| t.version()), log.len());
    if fixed() {
        assert!(a.is_err());
        assert_eq!(log.len(), 1);
    } else {
        assert!(a.is_ok());
        assert_eq!(log.len(), 2);
    }
}

/// Setup for D3: v0 create, v1 g1, v2 g2. A, which read v2, removes g1 and g2; its PUT of v3 is held while B's
/// OPTIMIZE compacts g1 and g2 into c at v3 (data_change = false). A's PUT then meets B's commit and A checks
/// for conflicts against v3. Spark's checker counts every Remove (ConflictChecker.scala:1216-1263) and fails A.
async fn d3_race(a_actions: Vec<Action>, a_op: DeltaOperation) -> (DeltaResult<u64>, BTreeSet<String>) {
    let (store, log_store) = setup().await;
    for g in ["g1.parquet", "g2.parquet"] {
        let t = load(&log_store).await;
        commit(&t, vec![add(g)], append()).await.unwrap();
    }
    let a = load(&log_store).await;
    let (pause, reached, resume) = paused();
    store.arm_before(3, pause);
    let writer_a = tokio::spawn(async move { commit(&a, a_actions, a_op).await });
    reached.await.unwrap();
    let b = load(&log_store).await;
    let b_version = commit(
        &b,
        vec![remove("g1.parquet", false), remove("g2.parquet", false), add_compacted("c.parquet")],
        DeltaOperation::Optimize {
            predicate: None,
            target_size: 1 << 20,
        },
    )
    .await
    .unwrap();
    eprintln!("  optimize B committed at v{b_version}");
    resume.send(()).unwrap();
    let reported = writer_a.await.unwrap();
    eprintln!("  writer A was told: {reported:?}");
    dump_log(&log_store).await;
    (reported, live_files(&log_store).await)
}

/// W7. A full overwrite (no predicate) replaces g1, g2 with n. Expected: a conflict. Observed: it commits at v4
/// and c, the compaction of the data it replaced, stays live next to n.
#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn d3_w7_overwrite_vs_optimize_keeps_old_data() {
    let (reported, live) = d3_race(
        vec![remove("g1.parquet", true), remove("g2.parquet", true), add("n.parquet")],
        DeltaOperation::Write {
            mode: SaveMode::Overwrite,
            partition_by: None,
            predicate: None,
        },
    )
    .await;
    eprintln!("WITNESS D3-W7: overwrite reported {reported:?}; live files {live:?} (c holds the old rows)");
    if fixed() {
        assert!(reported.is_err(), "the overwrite conflicts with the compaction of the files it replaces");
        assert!(live.contains("c.parquet") && !live.contains("n.parquet"));
    } else {
        assert_eq!(reported.unwrap(), 4);
        assert!(live.contains("c.parquet") && live.contains("n.parquet"));
    }
}

/// W8. A DELETE without a predicate removes g1 and g2. Observed: it commits and c stays live: nothing deleted.
#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn d3_w8_delete_all_vs_optimize_deletes_nothing() {
    let (reported, live) = d3_race(
        vec![remove("g1.parquet", true), remove("g2.parquet", true)],
        DeltaOperation::Delete { predicate: None },
    )
    .await;
    eprintln!("WITNESS D3-W8: delete reported {reported:?}; live files {live:?}");
    if fixed() {
        assert!(reported.is_err(), "the delete conflicts with the compaction of the files it removes");
    } else {
        assert_eq!(reported.unwrap(), 4);
    }
    assert!(live.contains("c.parquet"));
}

/// W9 (added 2026-12-16, for the re-check on upstream main). D1 at version 0, in the arm D2 lives in. One creator,
/// no other writer: its PUT of v0 lands and the answer is AlreadyExists. Expected: the create reports version 0 and
/// the log has one version. Observed on main 05b90103 (after #5094, which covers versions above 0 only): the creator
/// takes the "another writer created the table" arm, loads its own v0 and commits its table definition again at v1.
#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn d1_w9_lost_response_on_version_0() {
    let (store, log_store) = storage();
    store.arm(0, None);
    let a = CreateBuilder::new()
        .with_log_store(log_store.clone())
        .with_columns([long("id")])
        .with_save_mode(SaveMode::ErrorIfExists)
        .await;
    let told = a.as_ref().map(|t| t.version()).map_err(|e| e.to_string());
    eprintln!("  the only creator was told: {told:?}");
    let log = dump_log(&log_store).await;
    eprintln!("WITNESS D1-W9: one create, reported {told:?}; the log has {} versions", log.len());
    if fixed() {
        assert_eq!(told, Ok(Some(0)));
        assert_eq!(log.len(), 1);
    } else {
        assert_eq!(told, Ok(Some(1)));
        assert_eq!(log.len(), 2);
    }
}
