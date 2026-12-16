# [Bug]: The commit that creates a table is written twice if its put's response is lost (follow-up to #5086)

The sections below are those of delta-rs's bug report form.

## What happened?

#5094 fixed #5086 for commits above version 0: when a put lands and is reported as `AlreadyExists`, the retry loop
recognises its own bytes at that version and returns it as committed. The commit of version 0 does not go through
that loop. `PreparedCommit` writes it in its own branch, and that branch still treats `AlreadyExists` as "another
writer created the table": it loads the latest snapshot, which is its own version 0, and enters the retry loop with
it. The loop finds nothing newer and commits the same actions again as version 1.

For a first write to a new location, versions 0 and 1 then both carry the table's `protocol` and `metaData` and the
`add` of the same data file, and the write reports version 1. The snapshot reads correctly, because both versions
add the same path. A reader that consumes the log by version would see the rows twice, as #5086 shows for later
versions (by reading; not run for version 0).

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying delta-rs's
commit loop (`PreparedCommit`, the committer and the conflict checker) with
[Verus](https://github.com/verus-lang/verus), against a model of the Delta protocol's commit rules. One property is
that a transaction is in the log at most once. The verifier could not prove it after a put answered `AlreadyExists`,
in two places: the retry loop, which is #5086, and the branch for version 0, which is this report. The test below
reproduces it on main.
**LLM disclosure:** LLM tools helped us write the proof annotations, the test and this text. The finding itself comes
from the verifier.

**Where.** `crates/core/src/kernel/transaction/mod.rs` on `main` 05b90103 (2026-12-15), in
`impl IntoFuture for PreparedCommit`, lines 880–888:

```rust
Ok(CommitResponse::Conflict { .. })
| Err(TransactionError::VersionAlreadyExists(_)) => {
    // Table was created by another writer since the `table_data.is_none()`
    // check. Load the current table state and continue with the retry loop.
    debug!("version 0 already exists, loading table state for retry");
    attempt_number = 2;
    let latest_version: Version = log_store.get_latest_version(0).await?;
    EagerSnapshot::try_new(log_store.as_ref(), Some(latest_version)).await?
}
```

`unconfirmed_attempt`, which #5094 added, is set only inside the loop (line 1057), so the attempt at version 0 is
never compared with what the log holds.

**With #5140.** The open PR #5140 (for #4982, two concurrent creates) changes this branch: a commit that carries
`protocol` or `metaData` and finds version 0 taken fails, or is a no-op under `SaveMode::Ignore`. That is right when
another writer created the table. When version 0 is the writer's own commit, the writer is then told that its create
failed although it committed. We ran this case on the PR's head 81ae2b14 with `CreateBuilder` and
`SaveMode::ErrorIfExists`, one writer, no concurrency:

```
the only creator was told: Err("Generic DeltaTable error: A Delta table was created concurrently at this location; refusing to commit table initialization over it")
log v0: CREATE TABLE add [] remove []
```

A caller that retries a failed first write in append mode would then write its data a second time (by reading; not
run). The check below fits in front of #5140's change, so the two do not conflict.

## Expected behavior

If version 0 holds the bytes this commit just sent, return version 0 as committed, as the retry loop does for later
versions since #5094.

## Operating System

Linux

## Binding

Rust

## Bindings Version

main 05b90103 (`deltalake-core` 2.0.0, unreleased). Releases have the same branch, without #5094.

## Steps to reproduce

The test uses `LostResponseStore` from #5094 and sits next to that PR's tests.

1. Paste the function into `mod tests` at the end of `crates/core/src/kernel/transaction/mod.rs`.
2. Run `cargo test -p deltalake-core --features datafusion --lib lost_commit_response -- --nocapture`.

It fails on main and passes with the patch below; #5094's three tests pass in both runs.

<details><summary>Test (in <code>kernel/transaction/mod.rs</code>'s <code>mod tests</code>)</summary>

```rust
/// The first write to a new location creates the table at version 0. Its put lands, and the store reports
/// `AlreadyExists` (a lost response). Fails on main: the writer takes its own version 0 for another writer's table
/// and commits the same actions again as version 1.
#[cfg(feature = "datafusion")]
#[tokio::test]
async fn first_write_with_lost_commit_response_commits_once() {
    let store = Arc::new(LostResponseStore::default());
    store
        .lose_next_create
        .store(true, std::sync::atomic::Ordering::SeqCst);
    let url = Url::parse("memory:///lost_response_v0").unwrap();
    let result = crate::DeltaTableBuilder::from_url(url.clone())
        .unwrap()
        .with_storage_backend(store.clone(), url)
        .build()
        .unwrap()
        .write(vec![get_record_batch(None, false)])
        .await;
    println!(
        "observed: the write reported {:?}",
        result.as_ref().map(|t| t.version()).map_err(|e| e.to_string())
    );
    let log_store = match &result {
        Ok(table) => table.log_store(),
        Err(_) => {
            let url = Url::parse("memory:///lost_response_v0").unwrap();
            crate::DeltaTableBuilder::from_url(url.clone())
                .unwrap()
                .with_storage_backend(store.clone(), url)
                .build_storage()
                .unwrap()
        }
    };
    for version in 0..2 {
        let Some(bytes) = log_store.read_commit_entry(version).await.unwrap() else {
            println!("observed: v{version} absent");
            continue;
        };
        for line in std::str::from_utf8(&bytes).unwrap().lines() {
            let action: serde_json::Value = serde_json::from_str(line).unwrap();
            if let Some(path) = action["add"]["path"].as_str() {
                println!("observed: v{version} add {path}");
            } else if let Some(id) = action["metaData"]["id"].as_str() {
                println!("observed: v{version} metaData id {id}");
            }
        }
    }
    let table = result.expect("the write committed version 0");
    assert_eq!(table.version(), Some(0));
    assert!(log_store.read_commit_entry(1).await.unwrap().is_none());
}
```

</details>

**Who can trigger it.** Nobody on purpose. It needs the store to apply the create-only put of
`_delta_log/00000000000000000000.json` and the client to see `AlreadyExists`, which is what a retried put returns
after a response was lost (#5086 describes the S3 sequence). It can only happen on the commit that creates a table,
so it is much rarer than #5086.

**Impact.** Low on main: one duplicated commit at version 1, visible to readers of the log by version (change data
feed, streaming sources; by reading, not run), and a write that reports version 1 for a table it created at version
0. With #5140 as it stands, the effect becomes a create or first write that reports failure after it committed.

**Proposed fix.** In the version-0 branch, before treating `AlreadyExists` as another writer's table, read version 0
and compare it with the bytes sent, as the loop does. That is one extra read, and only when version 0 answers
`AlreadyExists`. The patch covers the `LogBytes` payload, like #5094. On main
05b90103 with the patch, the test above passes and so do the other 69 tests of `kernel::transaction`
(`cargo test -p deltalake-core --features datafusion --lib kernel::transaction`: 70 passed; 69 passed and 1 failed
without the patch). This patch is written for this report; it is not part of our verified port, which identifies
its own commit by a transaction id in the commitInfo.

<details><summary>Patch against main 05b90103</summary>

```diff
diff --git a/crates/core/src/kernel/transaction/mod.rs b/crates/core/src/kernel/transaction/mod.rs
index 14a319fa..8fc311a8 100644
--- a/crates/core/src/kernel/transaction/mod.rs
+++ b/crates/core/src/kernel/transaction/mod.rs
@@ -879,6 +879,25 @@ impl<'a> IntoFuture for PreparedCommit<'a> {
                         }
                         Ok(CommitResponse::Conflict { .. })
                         | Err(TransactionError::VersionAlreadyExists(_)) => {
+                            // A put can land even though its response is lost, so version 0 may
+                            // hold our own commit.
+                            if let CommitOrBytes::LogBytes(bytes) = &commit_or_bytes
+                                && log_store.read_commit_entry(0).await?.as_ref() == Some(bytes)
+                            {
+                                warn!(
+                                    version = 0,
+                                    "version holds our own commit, treating it as committed"
+                                );
+                                return Ok(PostCommit {
+                                    version: 0,
+                                    data,
+                                    create_checkpoint: false,
+                                    cleanup_expired_logs: None,
+                                    log_store,
+                                    table_data: None,
+                                    metrics: CommitMetrics { num_retries: 0 },
+                                });
+                            }
                             // Table was created by another writer since the `table_data.is_none()`
                             // check. Load the current table state and continue with the retry loop.
                             debug!("version 0 already exists, loading table state for retry");
```

</details>

## Relevant logs

On main 05b90103 (2026-12-16, cargo 1.96.0):

```
test kernel::transaction::tests::first_write_with_lost_commit_response_commits_once ... observed: the write reported Ok(Some(1))
observed: v0 metaData id 84a033d5-15da-441c-9a25-fd7aa8262f8c
observed: v0 add part-00000-81e8fc93-48ad-439d-93b9-1a58d8d8b003-c000.snappy.parquet
observed: v1 metaData id 84a033d5-15da-441c-9a25-fd7aa8262f8c
observed: v1 add part-00000-81e8fc93-48ad-439d-93b9-1a58d8d8b003-c000.snappy.parquet

thread 'kernel::transaction::tests::first_write_with_lost_commit_response_commits_once' (4127136) panicked at crates/core/src/kernel/transaction/mod.rs:1941:9:
assertion `left == right` failed
  left: Some(1)
 right: Some(0)
```

With the patch:

```
test kernel::transaction::tests::first_write_with_lost_commit_response_commits_once ... observed: the write reported Ok(Some(0))
observed: v0 metaData id 7c365b58-11dd-4ef9-9d76-eb4fc9b39e40
observed: v0 add part-00000-be434b75-3c23-424a-8e7d-9ccbffce9bf5-c000.snappy.parquet
observed: v1 absent
ok
```
