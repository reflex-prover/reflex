Thank you for filing this. We ran into the same issue independently while verifying TiKV's transaction layer with Verus, and we would like to share what we have in case it is useful: a client program that shows the lost update, and the one-line patch proposed above together with a test.

**Verified version.** We are verifying TiKV's transaction layer (`src/storage/txn/`) against an abstract Percolator model with [Verus](https://github.com/verus-lang/verus). For a pessimistic async-commit or 1PC prewrite, the verifier could prove that the minimum commit timestamp is above the `for_update_ts` of the lock it converts only under an extra assumption: that the request's `for_update_ts` is at least the lock's. The verified port of TiKV's transaction layer and its proof are public in [ReFlex](https://github.com/reflex-prover/reflex): [`src/ports/tikv`](https://github.com/reflex-prover/reflex/tree/main/src/ports/tikv), with a [summary of what is proved and what is trusted](https://github.com/reflex-prover/reflex/blob/main/docs/ghost-log/tikv/verification-summary.md) and [the record of the verified fixes](https://github.com/reflex-prover/reflex/blob/main/docs/ghost-log/tikv/fixes.md). The method is described in [the paper](https://arxiv.org/abs/2612.17672).

**Reproduction.** We ran it on v8.5.8 (`a1fdd6a`), on a single-node `tiup playground v8.5.8 --db 0 --kv 1 --pd 1 --tiflash 0 --without-monitor` with the default configuration (Ubuntu 24.04, x86_64). We have not run the program against a master build; by reading, the code involved is the same on master `83b716fd`.

The program below uses client-go: the version TiDB v8.5.8 pins, `c3b50791`. It sends single kvrpcpb requests
to the key's Region leader. It uses one fresh key `k`, a transaction `A` with start and `for_update_ts`
`F = S_A`, and a transaction `B`:

1. `B` prewrites `k` and commits it at `C2 > F`;
2. `A` sends `PessimisticLock(k, F, WakeUpModeForceLock, return_values)`. TiKV grants it as
   `LockedWithConflict` at `C2`, with `B`'s value;
3. `A` prewrites `k` at `for_update_ts F` with `DO_PESSIMISTIC_CHECK` and `ExpectedForUpdateTs = C2`. In
   `async` mode the prewrite uses async commit; in `onepc` mode it uses `try_one_pc`;
4. in `async` mode, `A` commits at the returned `min_commit_ts`;
5. the program prints `MvccGetByKey(k)` and then `Get(k)` at a fresh timestamp.

To run it, start the playground, put `main.go` and the `go.mod` below in an empty directory, run
`go mod tidy && go build -o repro .`, and then run `./repro 127.0.0.1:2379 async` or `onepc`. The program
needs Go 1.25; `GOTOOLCHAIN=auto` fetches it.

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
// A pessimistic transaction's async-commit (or one-phase) prewrite over a key it locked with conflict.
// Usage: repro <pd-addr> <mode>   mode: async | onepc
//
// Transaction B commits key k at C2; transaction A, whose for_update_ts F is below C2, locks k in force-lock mode
// (fair locking: TiKV grants the lock at C2, `LockedWithConflict`) and prewrites k with async commit (or 1PC) at its
// for_update_ts F, the lock's C2 as the expected for_update_ts. The question: is A's commit timestamp above C2?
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
	mvcc := func(k []byte, tag string) {
		r := send(k, tikvrpc.NewRequest(tikvrpc.CmdMvccGetByKey, &kvrpcpb.MvccGetByKeyRequest{Key: k})).Resp.(*kvrpcpb.MvccGetByKeyResponse)
		fmt.Printf("%s mvcc: error=%q\n  lock=%v\n  writes=%v\n", tag, r.Error, r.Info.GetLock(), r.Info.GetWrites())
	}
	get := func(k []byte, at uint64, tag string) {
		r := send(k, tikvrpc.NewRequest(tikvrpc.CmdGet, &kvrpcpb.GetRequest{Key: k, Version: at})).Resp.(*kvrpcpb.GetResponse)
		fmt.Printf("%s get at %d: value=%q not_found=%v error=%v\n", tag, at, r.Value, r.NotFound, r.Error)
	}

	k := []byte(fmt.Sprintf("p3-%d", time.Now().UnixNano()))
	// A begins: its start and its for_update_ts F (the statement's)
	sA := ts()
	fA := sA
	fmt.Printf("key %q  A.start_ts=%d A.for_update_ts=%d\n", k, sA, fA)

	// 1. B (optimistic, two-phase) writes k and commits at C2 > F
	sB := ts()
	pwB := &kvrpcpb.PrewriteRequest{
		Mutations:    []*kvrpcpb.Mutation{{Op: kvrpcpb.Op_Put, Key: k, Value: []byte("vB")}},
		PrimaryLock:  k,
		StartVersion: sB,
		LockTtl:      3000,
		MinCommitTs:  sB + 1,
		TxnSize:      1,
	}
	r1 := send(k, tikvrpc.NewRequest(tikvrpc.CmdPrewrite, pwB)).Resp.(*kvrpcpb.PrewriteResponse)
	fmt.Printf("1 B prewrite: errors=%v region_error=%v\n", r1.Errors, r1.RegionError)
	c2 := ts()
	r1c := send(k, tikvrpc.NewRequest(tikvrpc.CmdCommit, &kvrpcpb.CommitRequest{StartVersion: sB, Keys: [][]byte{k}, CommitVersion: c2})).Resp.(*kvrpcpb.CommitResponse)
	fmt.Printf("1 B commit at C2=%d: error=%v region_error=%v\n", c2, r1c.Error, r1c.RegionError)

	// 2. A locks k at F in force-lock mode (fair locking), returning the value: LockedWithConflict at C2
	lk := &kvrpcpb.PessimisticLockRequest{
		Mutations:    []*kvrpcpb.Mutation{{Op: kvrpcpb.Op_PessimisticLock, Key: k}},
		PrimaryLock:  k,
		StartVersion: sA,
		ForUpdateTs:  fA,
		LockTtl:      3000,
		WaitTimeout:  -1,
		MinCommitTs:  fA + 1,
		ReturnValues: true,
		WakeUpMode:   kvrpcpb.PessimisticLockWakeUpMode_WakeUpModeForceLock,
	}
	r2 := send(k, tikvrpc.NewRequest(tikvrpc.CmdPessimisticLock, lk)).Resp.(*kvrpcpb.PessimisticLockResponse)
	fmt.Printf("2 A acquire (force-lock): errors=%v results=%v region_error=%v\n", r2.Errors, r2.Results, r2.RegionError)
	mvcc(k, "2")

	// 3. A prewrites k at its for_update_ts F with async commit (or 1PC), the lock's C2 expected (client-go's
	// ForUpdateTsConstraints for a key locked with conflict); max_commit_ts well above (client-go: current TS + window)
	pwA := &kvrpcpb.PrewriteRequest{
		Mutations:              []*kvrpcpb.Mutation{{Op: kvrpcpb.Op_Put, Key: k, Value: []byte("vA")}},
		PrimaryLock:            k,
		StartVersion:           sA,
		LockTtl:                3000,
		ForUpdateTs:            fA,
		PessimisticActions:     []kvrpcpb.PrewriteRequest_PessimisticAction{kvrpcpb.PrewriteRequest_DO_PESSIMISTIC_CHECK},
		MinCommitTs:            fA + 1,
		MaxCommitTs:            ts() + (10000 << 18),
		TxnSize:                1,
		ForUpdateTsConstraints: []*kvrpcpb.PrewriteRequest_ForUpdateTSConstraint{{Index: 0, ExpectedForUpdateTs: c2}},
	}
	switch mode {
	case "async":
		pwA.UseAsyncCommit = true
		pwA.Secondaries = [][]byte{}
	case "onepc":
		pwA.TryOnePc = true
	default:
		fmt.Println("mode: async | onepc")
		os.Exit(2)
	}
	r3 := send(k, tikvrpc.NewRequest(tikvrpc.CmdPrewrite, pwA)).Resp.(*kvrpcpb.PrewriteResponse)
	fmt.Printf("3 A prewrite (%s): errors=%v region_error=%v min_commit_ts=%d one_pc_commit_ts=%d\n",
		mode, r3.Errors, r3.RegionError, r3.MinCommitTs, r3.OnePcCommitTs)
	cA := r3.MinCommitTs
	if mode == "onepc" {
		cA = r3.OnePcCommitTs
	}
	fmt.Printf("   A's commit timestamp %d vs C2 %d: %s\n", cA, c2, map[bool]string{true: "ABOVE C2", false: "AT OR BELOW C2"}[cA > c2])

	// 4. async: A commits at its minimum (the client's decision: the maximum over its one key)
	if mode == "async" && cA != 0 {
		r4 := send(k, tikvrpc.NewRequest(tikvrpc.CmdCommit, &kvrpcpb.CommitRequest{StartVersion: sA, Keys: [][]byte{k}, CommitVersion: cA})).Resp.(*kvrpcpb.CommitResponse)
		fmt.Printf("4 A commit at %d: error=%v region_error=%v\n", cA, r4.Error, r4.RegionError)
	}
	mvcc(k, "5")
	// 6. the key's latest value: A read B's value through its lock and committed after it, so A's should win
	get(k, ts(), "6")
}
```

</details>

**Output.** The prewrite is accepted with `min_commit_ts = C2 - 1`. `A` commits there, so `A`'s version sits under `B`'s,
and a read returns `B`'s value. Output of `async` mode on v8.5.8 (client-go's log lines removed):

```
key "p3-1793459048206172154"  A.start_ts=470144528728457218 A.for_update_ts=470144528728457218
1 B prewrite: errors=[] region_error=<nil>
1 B commit at C2=470144528728457220: error=<nil> region_error=<nil>
2 A acquire (force-lock): errors=[] results=[type:LockResultLockedWithConflict value:"vB" existence:true locked_with_conflict_ts:470144528728457220 ] region_error=<nil>
2 mvcc: error=""
  lock=type:PessimisticLock start_ts:470144528728457218 primary:"p3-1793459048206172154" last_change_ts:470144528728457220 versions_to_last_change:1
  writes=[start_ts:470144528728457219 commit_ts:470144528728457220 short_value:"vB" ]
3 A prewrite (async): errors=[] region_error=<nil> min_commit_ts=470144528728457219 one_pc_commit_ts=0
   A's commit timestamp 470144528728457219 vs C2 470144528728457220: AT OR BELOW C2
4 A commit at 470144528728457219: error=<nil> region_error=<nil>
5 mvcc: error=""
  lock=<nil>
  writes=[start_ts:470144528728457219 commit_ts:470144528728457220 short_value:"vB"  start_ts:470144528728457218 commit_ts:470144528728457219 short_value:"vA" ]
6 get at 470144528728457222: value="vB" not_found=false error=<nil>
```

`onepc` mode gives the same result with `one_pc_commit_ts = C2 - 1`:

```
3 A prewrite (onepc): errors=[] region_error=<nil> min_commit_ts=0 one_pc_commit_ts=470144528754671619
   A's commit timestamp 470144528754671619 vs C2 470144528754671620: AT OR BELOW C2
5 mvcc: error=""
  lock=<nil>
  writes=[start_ts:470144528754671619 commit_ts:470144528754671620 short_value:"vB"  start_ts:470144528754671618 commit_ts:470144528754671619 short_value:"vA" ]
6 get at 470144528754671622: value="vB" not_found=false error=<nil>
```

**Patch.** It passes `for_update_ts_to_write` (the larger of the request's and the converted lock's `for_update_ts`, which the converted lock already records) to `async_commit_timestamps`, instead of `self.txn_props.for_update_ts()`.

We made the same change in our Verus port. Verus now proves that every pessimistic async-commit or 1PC prewrite's minimum commit timestamp is above the `for_update_ts` of the lock it converts, without any assumption on the client's `for_update_ts`.

Tests: the patch was written against master `2ee9caf` and applies to master `83b716fd`. On `83b716fd` with the patch, `cargo test -p tikv --lib storage::` passes (452 passed, 1 ignored). It adds one test, `test_pessimistic_async_min_commit_ts_above_converted_lock`, which failed without the fix when we ran it on `2ee9caf`. On a v8.5.8 TiKV built with the patch, the program above reports A's commit at `C2 + 1`, and the read returns A's value.

<details><summary>Patch (the fix and its test)</summary>

```diff
diff --git a/src/storage/txn/actions/prewrite.rs b/src/storage/txn/actions/prewrite.rs
index f6c4bf7..0151a14 100644
--- a/src/storage/txn/actions/prewrite.rs
+++ b/src/storage/txn/actions/prewrite.rs
@@ -709,7 +709,7 @@ impl<'a> PrewriteMutation<'a> {
                 &self.key,
                 &mut lock,
                 self.txn_props.start_ts,
-                self.txn_props.for_update_ts(),
+                for_update_ts_to_write,
                 self.txn_props.max_commit_ts(),
                 txn,
             );
@@ -3179,4 +3179,34 @@ pub mod tests {
             err
         );
     }
+
+    #[test]
+    fn test_pessimistic_async_min_commit_ts_above_converted_lock() {
+        // A pessimistic async-commit prewrite that converts a lock taken with conflict
+        // (the lock's for_update_ts is the newer commit's) must compute its minimum
+        // commit timestamp above that for_update_ts, not only above the request's.
+        let mut engine = crate::storage::TestEngineBuilder::new().build().unwrap();
+        let k = b"k";
+        // B commits k at 20
+        must_prewrite_put(&mut engine, k, b"vb", k, 15);
+        must_commit(&mut engine, k, 15, 20);
+        // A (start 10, for_update_ts 10) locks k with conflict: the lock is at 20
+        crate::storage::txn::actions::acquire_pessimistic_lock::tests::must_succeed_allow_lock_with_conflict(
+            &mut engine, k, k, 10, 10, false, false, 3000,
+        )
+        .assert_locked_with_conflict(Some(b"vb"), 20);
+        // A prewrites k with async commit at its old for_update_ts
+        let min_commit_ts = must_pessimistic_prewrite_put_async_commit(
+            &mut engine,
+            k,
+            b"va",
+            k,
+            &Some(vec![]),
+            10,
+            10,
+            DoPessimisticCheck,
+            11,
+        );
+        assert!(min_commit_ts > 20.into(), "min_commit_ts {:?}", min_commit_ts);
+    }
 }
```

</details>

Please feel free to use any of this.

**LLM disclosure:** LLM tools helped us write the proof annotations, the client program and this text. The finding comes from the verification.
