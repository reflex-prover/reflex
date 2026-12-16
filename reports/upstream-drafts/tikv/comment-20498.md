Thank you for filing this. We ran into the same issue independently while verifying TiKV's transaction layer with Verus, and we would like to share what we have in case it is useful: a client program that reproduces the state and the panic, and a patch with tests for the first change proposed above (refusing the late request).

**Verified version.** We are verifying TiKV's transaction layer (`src/storage/txn/`) against an abstract Percolator model with [Verus](https://github.com/verus-lang/verus). The model forbids a new pessimistic lock on a key where the same transaction already has a commit record, and for the force-lock path the verifier could not prove that the acquire never grants one. The verified port of TiKV's transaction layer and its proof are public in [ReFlex](https://github.com/reflex-prover/reflex): [`src/ports/tikv`](https://github.com/reflex-prover/reflex/tree/main/src/ports/tikv), with a [summary of what is proved and what is trusted](https://github.com/reflex-prover/reflex/blob/main/docs/ghost-log/tikv/verification-summary.md) and [the record of the verified fixes](https://github.com/reflex-prover/reflex/blob/main/docs/ghost-log/tikv/fixes.md). The method is described in [the paper](https://arxiv.org/abs/2612.17672).

**Reproduction.** We ran it on v8.5.8 (`a1fdd6a`), on a single-node `tiup playground v8.5.8 --db 0 --kv 1 --pd 1 --tiflash 0 --without-monitor` with the default configuration (Ubuntu 24.04, x86_64). We have not run the program against a master build; by reading, the code involved is the same on master `83b716fd`.

The program below uses client-go: the version TiDB v8.5.8 pins, `c3b50791`. It sends single kvrpcpb requests
to the key's Region leader and takes its timestamps from PD. It uses one fresh key `k` and one transaction
`T` with start `S`:

1. `PessimisticLock(k, primary k, S, for_update_ts S)`, in normal mode;
2. `Prewrite(Put k, primary k, S, for_update_ts S, DO_PESSIMISTIC_CHECK)`;
3. `Commit(k, S, C)`, with a fresh `C`;
4. the stale request: step 1 again, in `WakeUpModeForceLock`, as a retried or delayed copy would arrive;
5. `MvccGetByKey(k)`;
6. `BatchRollback(k, S)`.

To run it, start the playground, put `main.go` and the `go.mod` below in an empty directory, run
`go mod tidy && go build -o repro .`, and then run `./repro 127.0.0.1:2379 rollback`. The program needs Go
1.25; `GOTOOLCHAIN=auto` fetches it. The run crashes the TiKV node, so restart the playground before running
it again.

The `inspect` mode stops after step 5. The `check` mode sends, as step 6, what a resolver sends on meeting the
lock: `CheckTxnStatus` with `resolving_pessimistic_lock`. That path handles the state correctly, as fixed for
pingcap/tidb#43540.

<details><summary>go.mod</summary>

```
module repro

go 1.25.12

require (
	github.com/pingcap/kvproto v0.0.0-20260608025309-50b863799195
	github.com/tikv/client-go/v2 v2.0.8-0.20260803075849-c3b50791b9fb
)
```

</details>

<details><summary>main.go</summary>

```go
// A pessimistic lock request of transaction T that reaches TiKV after T committed the key.
// Usage: repro <pd-addr> <mode>   mode: inspect | check | rollback | cleanup
package main

import (
	"context"
	"fmt"
	"os"
	"time"

	"github.com/pingcap/kvproto/pkg/kvrpcpb"
	"github.com/tikv/client-go/v2/oracle"
	"github.com/tikv/client-go/v2/tikv"
	"github.com/tikv/client-go/v2/tikvrpc"
	"github.com/tikv/client-go/v2/txnkv"
)

func must(err error) {
	if err != nil {
		fmt.Println("FATAL:", err)
		os.Exit(1)
	}
}

func main() {
	pd, mode := os.Args[1], os.Args[2]
	client, err := txnkv.NewClient([]string{pd})
	must(err)
	store := client.KVStore
	ctx := context.Background()
	ts := func() uint64 {
		t, err := store.GetOracle().GetTimestamp(ctx, &oracle.Option{TxnScope: oracle.GlobalTxnScope})
		must(err)
		return t
	}
	send := func(key []byte, req *tikvrpc.Request) *tikvrpc.Response {
		bo := tikv.NewBackofferWithVars(ctx, 20000, nil)
		loc, err := store.GetRegionCache().LocateKey(bo, key)
		must(err)
		resp, err := store.SendReq(bo, req, loc.Region, 10*time.Second)
		must(err)
		return resp
	}
	k := []byte(fmt.Sprintf("p1-%d", time.Now().UnixNano()))
	t1 := ts()
	fmt.Printf("key %q  T.start_ts=%d\n", k, t1)

	lock := func(fut uint64, mode kvrpcpb.PessimisticLockWakeUpMode) *kvrpcpb.PessimisticLockResponse {
		req := &kvrpcpb.PessimisticLockRequest{
			Mutations:    []*kvrpcpb.Mutation{{Op: kvrpcpb.Op_PessimisticLock, Key: k}},
			PrimaryLock:  k,
			StartVersion: t1,
			ForUpdateTs:  fut,
			LockTtl:      3000,
			WaitTimeout:  -1,
			MinCommitTs:  fut + 1,
			WakeUpMode:   mode,
		}
		return send(k, tikvrpc.NewRequest(tikvrpc.CmdPessimisticLock, req)).Resp.(*kvrpcpb.PessimisticLockResponse)
	}
	// 1. T locks k (normal mode), 2. prewrites it pessimistically, 3. commits it.
	r1 := lock(t1, kvrpcpb.PessimisticLockWakeUpMode_WakeUpModeNormal)
	fmt.Printf("1 acquire: errors=%v region_error=%v\n", r1.Errors, r1.RegionError)
	pw := &kvrpcpb.PrewriteRequest{
		Mutations:          []*kvrpcpb.Mutation{{Op: kvrpcpb.Op_Put, Key: k, Value: []byte("v1")}},
		PrimaryLock:        k,
		StartVersion:       t1,
		LockTtl:            3000,
		ForUpdateTs:        t1,
		PessimisticActions: []kvrpcpb.PrewriteRequest_PessimisticAction{kvrpcpb.PrewriteRequest_DO_PESSIMISTIC_CHECK},
		MinCommitTs:        t1 + 1,
		TxnSize:            1,
	}
	r2 := send(k, tikvrpc.NewRequest(tikvrpc.CmdPrewrite, pw)).Resp.(*kvrpcpb.PrewriteResponse)
	fmt.Printf("2 prewrite: errors=%v region_error=%v\n", r2.Errors, r2.RegionError)
	t2 := ts()
	cm := &kvrpcpb.CommitRequest{StartVersion: t1, Keys: [][]byte{k}, CommitVersion: t2}
	r3 := send(k, tikvrpc.NewRequest(tikvrpc.CmdCommit, cm)).Resp.(*kvrpcpb.CommitResponse)
	fmt.Printf("3 commit at %d: error=%v region_error=%v\n", t2, r3.Error, r3.RegionError)

	// 4. T's lock request, late: the same for_update_ts as step 1, force-lock mode (allow_lock_with_conflict).
	r4 := lock(t1, kvrpcpb.PessimisticLockWakeUpMode_WakeUpModeForceLock)
	fmt.Printf("4 late acquire (force-lock): errors=%v results=%v region_error=%v\n", r4.Errors, r4.Results, r4.RegionError)

	mvcc := func(tag string) {
		r := send(k, tikvrpc.NewRequest(tikvrpc.CmdMvccGetByKey, &kvrpcpb.MvccGetByKeyRequest{Key: k})).Resp.(*kvrpcpb.MvccGetByKeyResponse)
		fmt.Printf("%s mvcc: error=%q\n  lock=%v\n  writes=%v\n", tag, r.Error, r.Info.GetLock(), r.Info.GetWrites())
	}
	mvcc("5")

	switch mode {
	case "inspect":
	case "check": // what a resolver does on meeting the lock: check T's status through the lock's primary
		c := &kvrpcpb.CheckTxnStatusRequest{PrimaryKey: k, LockTs: t1, CallerStartTs: ts(), CurrentTs: ts(),
			RollbackIfNotExist: true, ResolvingPessimisticLock: true, VerifyIsPrimary: true}
		r := send(k, tikvrpc.NewRequest(tikvrpc.CmdCheckTxnStatus, c)).Resp.(*kvrpcpb.CheckTxnStatusResponse)
		fmt.Printf("6 check_txn_status: error=%v action=%v commit_version=%d lock_ttl=%d\n", r.Error, r.Action, r.CommitVersion, r.LockTtl)
		mvcc("7")
	case "rollback": // a rollback of T on k (the client's BatchRollback)
		r := send(k, tikvrpc.NewRequest(tikvrpc.CmdBatchRollback, &kvrpcpb.BatchRollbackRequest{StartVersion: t1, Keys: [][]byte{k}})).Resp.(*kvrpcpb.BatchRollbackResponse)
		fmt.Printf("6 batch_rollback: error=%v region_error=%v\n", r.Error, r.RegionError)
	case "cleanup": // Cleanup with current_ts 0 (no TTL check)
		r := send(k, tikvrpc.NewRequest(tikvrpc.CmdCleanup, &kvrpcpb.CleanupRequest{Key: k, StartVersion: t1, CurrentTs: 0})).Resp.(*kvrpcpb.CleanupResponse)
		fmt.Printf("6 cleanup: error=%v commit_version=%d region_error=%v\n", r.Error, r.CommitVersion, r.RegionError)
	}
}
```

</details>

**Output.** Step 4 succeeds with `LockResultLockedWithConflict`, and its `locked_with_conflict_ts` is `T`'s own commit.
Step 5 then shows `T`'s pessimistic lock and `T`'s commit record on `k` together. Output of `rollback` mode on
v8.5.8 (client-go's log lines removed):

```
key "p1-1793328750962379376"  T.start_ts=470110372084056066
1 acquire: errors=[] region_error=<nil>
2 prewrite: errors=[] region_error=<nil>
3 commit at 470110372110270465: error=<nil> region_error=<nil>
4 late acquire (force-lock): errors=[] results=[type:LockResultLockedWithConflict value:"v1" existence:true locked_with_conflict_ts:470110372110270465 ] region_error=<nil>
5 mvcc: error=""
  lock=type:PessimisticLock start_ts:470110372084056066 primary:"p1-1793328750962379376" last_change_ts:470110372110270465 versions_to_last_change:1
  writes=[start_ts:470110372084056066 commit_ts:470110372110270465 short_value:"v1" ]
6 batch_rollback: error=<nil> region_error=epoch_not_match:<>
```

TiKV's log, followed by the playground reporting `tikv-0 quit: exit status 1`:

```
[2026/10/30 02:52:31.914 +00:00] [FATAL] [lib.rs:479] ["txn record found but not expected: Write { write_type: Put, start_ts: TimeStamp(470110372084056066), short_value: \"7631\", has_overlapped_rollback: false, gc_fence: None, last_change: Unknown, txn_source: 0 } 470110372110270465 txn @470110372084056066 Lock { lock_type: Pessimistic, primary_key: 70312D31373933333238373530393632333739333736, start_ts: TimeStamp(470110372084056066), ttl: 3000, short_value: , for_update_ts: TimeStamp(470110372110270465), txn_size: 0, min_commit_ts: TimeStamp(470110372084056067), use_async_commit: false, secondaries: [], rollback_ts: [], last_change: Exist { last_change_ts: TimeStamp(470110372110270465), estimated_versions_to_last_change: 1 }, txn_source: 0, is_locked_with_conflict: true, generation: 0 } [region_id=4]"]
```

**Patch.** In `acquire_pessimistic_lock`, after the rollback checks, the patch looks up the transaction's own commit record on the key (`reader.get_txn_commit_record`) and refuses the request with `Committed` if there is one. Only a key whose newest record lies above the transaction's start needs the look-up. This removes the state, so `rollback_lock`'s panic arm cannot be reached from it. We have not made the second change (returning an error from `rollback_lock` instead of panicking).

We made the same change in our Verus port. Verus now proves that the acquire never grants a lock on a key where the same transaction has a commit record; before, the proof needed that as an assumption about the request.

Tests: the patch was written against master `2ee9caf` and applies to master `83b716fd`. On `83b716fd` with the patch, `cargo test -p tikv --lib storage::` passes (452 passed, 1 ignored). It adds one test, `test_stale_lock_request_after_own_commit_is_refused`, which failed without the fix when we ran it on `2ee9caf`. Four existing tests change:
- `test_pessimistic_lock` asserted the behaviour reported here, under the comment "Currently we cannot avoid this". It now expects the refusal.
- `test_lock_with_conflict` used the same `start_ts` for the committing transaction and the acquiring one. The committing transaction now has its own.
- `test_check_txn_status_resolving_primary_pessimistic_lock` and `test_check_async_commit_secondary_locks` built the stale lock with the acquire. They now put it directly (`must_put_stale_pessimistic_lock`), so the resolvers' handling of the lock (pingcap/tidb#43540) stays tested.

On a v8.5.8 TiKV built with the patch, the program above gets `Committed` for the late request and for the `BatchRollback`, and the node keeps running.

<details><summary>Patch (the fix and its tests)</summary>

```diff
diff --git a/src/storage/mvcc/mod.rs b/src/storage/mvcc/mod.rs
index c9c968b..3c1258f 100644
--- a/src/storage/mvcc/mod.rs
+++ b/src/storage/mvcc/mod.rs
@@ -501,6 +501,32 @@ pub mod tests {
     use super::*;
     use crate::storage::kv::{Engine, Modify, ScanMode, SnapContext, Snapshot, WriteData};
 
+    /// Puts a pessimistic lock of `start_ts` on `key` directly, as a stale lock request
+    /// would have left it (the acquire refuses such a request now).
+    pub fn must_put_stale_pessimistic_lock<E: Engine>(
+        engine: &mut E,
+        key: &[u8],
+        primary: &[u8],
+        start_ts: impl Into<TimeStamp>,
+        for_update_ts: impl Into<TimeStamp>,
+        ttl: u64,
+    ) {
+        let start_ts = start_ts.into();
+        let lock = txn_types::PessimisticLock {
+            primary: primary.to_vec().into_boxed_slice(),
+            start_ts,
+            ttl,
+            for_update_ts: for_update_ts.into(),
+            min_commit_ts: start_ts.next(),
+            last_change: txn_types::LastChange::default(),
+            is_locked_with_conflict: true,
+        };
+        let cm = concurrency_manager::ConcurrencyManager::new_for_test(start_ts);
+        let mut txn = MvccTxn::new(start_ts, cm);
+        txn.put_pessimistic_lock(Key::from_raw(key), lock, true);
+        write(engine, &Context::default(), txn.into_modifies());
+    }
+
     pub fn write<E: Engine>(engine: &E, ctx: &Context, modifies: Vec<Modify>) {
         if !modifies.is_empty() {
             engine
diff --git a/src/storage/txn/actions/acquire_pessimistic_lock.rs b/src/storage/txn/actions/acquire_pessimistic_lock.rs
index b53ef2b..669874b 100644
--- a/src/storage/txn/actions/acquire_pessimistic_lock.rs
+++ b/src/storage/txn/actions/acquire_pessimistic_lock.rs
@@ -12,6 +12,7 @@ use crate::storage::{
     Snapshot,
     mvcc::{
         Error as MvccError, ErrorInner, MvccTxn, Result as MvccResult, SnapshotReader,
+        TxnCommitRecord,
         metrics::{MVCC_CONFLICT_COUNTER, MVCC_DUPLICATE_CMD_COUNTER_VEC},
     },
     txn::{
@@ -225,6 +226,28 @@ pub fn acquire_pessimistic_lock<S: Snapshot>(
             }
         }
 
+        // A request of a transaction that has committed the key is a stale one (a
+        // retried or delayed copy that arrived after the commit): refuse it instead of
+        // locking the key over the transaction's own commit record. A commit record of
+        // the transaction lies above its start, so only a key with a newer record needs
+        // the look-up.
+        if commit_ts > reader.start_ts {
+            if let TxnCommitRecord::SingleRecord {
+                commit_ts: own_commit_ts,
+                write: own_write,
+            } = reader.get_txn_commit_record(&key)?
+            {
+                if own_write.write_type != WriteType::Rollback {
+                    return Err(ErrorInner::Committed {
+                        start_ts: reader.start_ts,
+                        commit_ts: own_commit_ts,
+                        key: key.into_raw()?,
+                    }
+                    .into());
+                }
+            }
+        }
+
         // Check data constraint when acquiring pessimistic lock.
         check_data_constraint(reader, should_not_exist, &write, commit_ts, &key).or_else(|e| {
             if is_already_exist(&e) {
@@ -1100,9 +1123,9 @@ pub mod tests {
         must_pessimistic_prewrite_put_err(&mut engine, k, v, k, 26, 26, DoPessimisticCheck);
         must_unlocked(&mut engine, k);
         must_get_none(&mut engine, k, 28);
-        // Currently we cannot avoid this.
-        must_succeed(&mut engine, k, k, 26, 29);
-        pessimistic_rollback::tests::must_success(&mut engine, k, 26, 29);
+        // Acquire lock of the transaction that committed the key, at a larger
+        // for_update_ts, should fail too.
+        must_err(&mut engine, k, k, 26, 29);
         must_unlocked(&mut engine, k);
 
         // Non pessimistic key in pessimistic transaction.
@@ -2081,8 +2104,8 @@ pub mod tests {
 
         let mut engine = TestEngineBuilder::new().build().unwrap();
 
-        must_prewrite_put(&mut engine, b"k1", b"v1", b"k1", 10);
-        must_commit(&mut engine, b"k1", 10, 20);
+        must_prewrite_put(&mut engine, b"k1", b"v1", b"k1", 5);
+        must_commit(&mut engine, b"k1", 5, 20);
 
         // Normal cases.
         must_succeed_allow_lock_with_conflict(&mut engine, b"k1", b"k1", 10, 30, false, false, 1)
@@ -2976,4 +2999,32 @@ pub mod tests {
             other => panic!("expected KeyIsLocked, got {:?}", other),
         }
     }
+
+    #[test]
+    fn test_stale_lock_request_after_own_commit_is_refused() {
+        // A lock request of a transaction that has committed the key (a retried or delayed
+        // copy) must not lock the key over the transaction's own commit record: a
+        // rollback of the transaction there would then panic in `rollback_lock`.
+        let mut engine = TestEngineBuilder::new().build().unwrap();
+        let k = b"k";
+        must_succeed(&mut engine, k, k, 10, 10);
+        must_pessimistic_prewrite_put(&mut engine, k, b"v", k, 10, 10, DoPessimisticCheck);
+        must_commit(&mut engine, k, 10, 20);
+
+        // force-lock mode: the newer record is the transaction's own commit
+        let e = acquire_pessimistic_lock_allow_lock_with_conflict(
+            &mut engine, k, k, 10, 10, false, false, false, false, 3000,
+        )
+        .unwrap_err();
+        assert!(matches!(e, MvccError(box ErrorInner::Committed { .. })), "{:?}", e);
+        must_unlocked(&mut engine, k);
+
+        // normal mode with a for_update_ts above the commit
+        let e = must_err(&mut engine, k, k, 10, 25);
+        assert!(matches!(e, MvccError(box ErrorInner::Committed { .. })), "{:?}", e);
+        must_unlocked(&mut engine, k);
+
+        // a rollback of the committed transaction is refused, not a panic
+        must_rollback_err(&mut engine, k, 10);
+    }
 }
diff --git a/src/storage/txn/commands/check_secondary_locks.rs b/src/storage/txn/commands/check_secondary_locks.rs
index 9037c20..13f4f0b 100644
--- a/src/storage/txn/commands/check_secondary_locks.rs
+++ b/src/storage/txn/commands/check_secondary_locks.rs
@@ -454,17 +454,9 @@ pub mod tests {
         //               |  9: start_ts = 7
         //               |  5: rollback
         //               |  3: start_ts = 1
-        must_acquire_pessimistic_lock_allow_lock_with_conflict(
-            &mut engine,
-            b"k1",
-            b"key",
-            7,
-            7,
-            true,
-            false,
-            10,
-        )
-        .assert_locked_with_conflict(None, 15);
+        // (The acquire refuses a force-lock request of the committed transaction now; the
+        // lock such a request used to leave is put directly.)
+        must_put_stale_pessimistic_lock(&mut engine, b"k1", b"key", 7, 15, 10);
         match check_secondary(b"k1", 7) {
             SecondaryLocksStatus::Committed(ts) => {
                 assert!(ts.eq(&9.into()));
diff --git a/src/storage/txn/commands/check_txn_status.rs b/src/storage/txn/commands/check_txn_status.rs
index a7792b7..d9729ac 100644
--- a/src/storage/txn/commands/check_txn_status.rs
+++ b/src/storage/txn/commands/check_txn_status.rs
@@ -1440,19 +1440,10 @@ pub mod tests {
         );
         must_commit(&mut engine, k1, ts(1, 0), ts(2, 0));
 
-        // 1. Test resolve the stale pessimistic primary lock. Note the force lock
-        // could succeed only if there's no corresponding rollback record.
-        must_acquire_pessimistic_lock_allow_lock_with_conflict(
-            &mut engine,
-            k1,
-            k1,
-            ts(1, 0),
-            ts(1, 0),
-            false,
-            false,
-            10,
-        )
-        .assert_locked_with_conflict(Some(v1), ts(2, 0));
+        // 1. Test resolve the stale pessimistic primary lock. The acquire refuses a
+        // force-lock request of the committed transaction now, so the lock such a
+        // request used to leave is put directly.
+        must_put_stale_pessimistic_lock(&mut engine, k1, k1, ts(1, 0), ts(2, 0), 10);
 
         // Try to resolve k2, the stale pessimistic lock is on k1, the check txn status
         // result should be "committed".
```

</details>

Please feel free to use any of this. We are glad to adjust the patch if another shape fits better.

**LLM disclosure:** LLM tools helped us write the proof annotations, the client program and this text. The finding comes from the verification.
