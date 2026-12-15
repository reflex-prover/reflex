#!/usr/bin/env bash
# [A21] Negative controls for the guarded ghost resources (src/protocol/ghost_log_handle.rs): ways of touching a
# GLog or a guarded resource (OpenRaft's TlHandle stands for the macro's handles) other than through its interface, or against its rule, each of which Verus must reject; and the
# list of the places allowed to install a fresh or restarted handle. Each control is a temporary module added to
# the crate and removed again; the script fails if any control is accepted or a new/reset caller is not listed.
#   scripts/glog_negative_controls.sh <verus>
set -uo pipefail
verus=$1
cd "$(dirname "$0")/.."
[ -z "$(git status --porcelain src/protocol/mod.rs)" ] || { echo "src/protocol/mod.rs has changes: commit them first" >&2; exit 2; }
head='use vstd::prelude::*; use crate::protocol::ghost_log_handle::{GLog, GHist, HistPoint}; use crate::ports::openraft::coupling::tlh::{TlHandle, TlPoint}; use crate::ports::openraft::coupling::tickets::TLog; use crate::protocol::RaftOR::types::LConstants; use crate::protocol::ghost_log_core::Entry; use crate::protocol::ghost_log_local::LocalInv; use crate::protocol::ghost_log_core::LogProtocol; verus! {'
rc=0
group() {   # name, expected message, expected number of rejections, body (several functions: one phase of the checker)
    printf '%s\n%s\n}\n' "$head" "$4" > src/protocol/zz_neg.rs
    echo 'pub mod zz_neg;' >> src/protocol/mod.rs
    out=$("$verus" --crate-type=dylib src/lib.rs --verify-module protocol::zz_neg 2>&1)
    git checkout -q src/protocol/mod.rs; rm -f src/protocol/zz_neg.rs
    n=$(echo "$out" | grep -c "^error.*\($2\)")
    if [ "$n" -eq "$3" ]; then echo "rejected: $1 ($n of $3: $2)"; else echo "ACCEPTED: $1 ($n of $3 rejected)"; echo "$out" | grep "^error" | head -20; rc=1; fi
}

# --- around the interface (one group per phase of the checker: an earlier phase's error hides a later one's) ---
group "write a private field (GLog, TlHandle, GHist)" "private" 3 '
    proof fn bad1<P: LocalInv>(tracked g: &mut GLog<P>) { g.log = Seq::empty(); }
    proof fn bad2(tracked g: &mut TlHandle, v: TLog) { g.v = v; }
    proof fn bad3<A>(tracked g: &mut GHist<A>, l: Seq<A>) { g.h = l; }'
group "build a handle with chosen contents (GLog, TlHandle)" "private\|opaque datatype" 2 '
    proof fn bad1<P: LocalInv>(l: Seq<Entry<P>>, c: P::Consts) -> (tracked g: GLog<P>) { GLog { s0: P::init(), log: l, c: c, cert: None } }
    proof fn bad2(v: TLog) -> (tracked g: TlHandle) { TlHandle { v: v } }'
group "use spec_of as a value" "expected mode proof\|mode spec" 2 '
    proof fn bad1<P: LocalInv>(l: Seq<Entry<P>>, c: P::Consts) -> (tracked g: GLog<P>) { GLog::spec_of(l, c) }
    proof fn bad2(v: TLog) -> (tracked g: TlHandle) { TlHandle::spec_of(v) }'
group "keep a copy of a handle and put it back" "use of moved value" 2 '
    proof fn bad1<P: LocalInv>(tracked g: GLog<P>, f: P::Field, v: P::Value) -> (tracked r: GLog<P>) { let tracked saved = g; let tracked h = g; saved }
    proof fn bad2(tracked g: TlHandle) -> (tracked r: (TlHandle, TlHandle)) { let tracked a = g; let tracked b = g; (a, b) }'

# --- against the rule ---
group "a send in an uncertified segment / one the permission does not name / a close uncertified / a certification that does not hold / a write that is not the permission's next / unchecked closed segments / a change outside a resource rule / a rollback the rule does not allow / a restart from a value that is no ticket history / a log value not shown legal / a certification that drops recorded sends / taking back a record that is no dangling opener / a restarted log not shown legal / a history rewritten instead of extended / a history rolled back to a point that is no prefix / a Qdrant event log rewritten" "precondition not satisfied" 16 '
    proof fn bad1<P: LocalInv>(tracked g: &mut GLog<P>, m: P::Msg) requires old(g).perm() is None { g.send(0, m); }
    proof fn bad2<P: LocalInv>(tracked g: &mut GLog<P>, m: P::Msg) requires old(g).perm() is Some { g.send(0, m); }
    proof fn bad3<P: LocalInv>(tracked g: &mut GLog<P>) requires old(g).perm() is None { g.close_done(); }
    proof fn bad4<P: LocalInv>(tracked g: &mut GLog<P>, p: crate::protocol::ghost_log_node::Perm<P>) requires old(g).perm() is None { g.certify_with(p, Seq::empty()); }
    proof fn bad17<P: LocalInv>(tracked g: &mut GLog<P>, f: P::Field, v: P::Value) requires old(g).perm() is Some { g.set_next(f, v); }
    proof fn bad5<P: LocalInv>(tracked g: &mut GLog<P>, es: Seq<Entry<P>>) { crate::protocol::ghost_log_stepwise::record_closed::<P>(g, es); }
    proof fn bad9<P: LocalInv>(tracked g: &mut GLog<P>, l2: Seq<Entry<P>>) requires old(g)@.is_prefix_of(l2) { crate::protocol::ghost_log_stepwise::record_to::<P>(g, l2); }
    proof fn bad10<P: LocalInv>(tracked g: &mut GLog<P>, p: crate::protocol::ghost_log_node::Perm<P>) requires crate::protocol::ghost_log_node::certified::<P>(old(g)@, old(g).consts(), p) { g.certify_with(p, Seq::empty()); }
    proof fn bad11<P: LocalInv>(tracked g: &mut GLog<P>, l0: Seq<Entry<P>>) requires old(g)@.len() > 0, old(g)@ == l0.push(old(g)@.last()) { g.retract_opener(l0); }
    proof fn bad12<P: LocalInv>(l: Seq<Entry<P>>, c: P::Consts) -> (tracked g: GLog<P>) { GLog::from_log(l, c) }
    proof fn bad13<A>(tracked g: &mut GHist<A>, l: Seq<A>) { g.extend_to(l); }
    proof fn bad14<A>(tracked g: &mut GHist<A>, tracked c: HistPoint<A>) { g.rollback(c); }
    proof fn bad16(tracked g: &mut crate::ports::qdrant::host::handles::EventLogH, v: crate::ports::qdrant::host::events::EventLog) { g.update(v, ()); }
    proof fn bad6(tracked g: &mut TlHandle, v: TLog, env: LConstants) { g.update(v, env); }
    proof fn bad7(tracked g: &mut TlHandle, tracked c: TlPoint) { g.rollback(c); }
    proof fn bad8(tracked g: &mut TlHandle, v: TLog) { g.reset(v); }'

# --- who may install a fresh or restarted handle ---
# (the type cannot stop a handle being replaced by a new one; these are the only places that do)
allowed='src/ports/pqsee/trace.rs:GHist::new
src/ports/pqsee/io.rs:GHist::new
src/ports/pqsee/coupling.rs:GLog::new_from
src/ports/smoltcp/socket/tcp.rs:GLog::new
src/ports/tikv/storage/txn/sched_store.rs:GLog::<TikvP>::from_log
src/ports/kad/behaviour.rs:GLog::new_from
src/ports/raftrs/raft.rs:GLog::new
src/protocol/Qdrant/dist_log.rs:GLog::new_from
src/ports/quinn/connection/streams/state.rs:GLog::new_from
src/ports/deltars/coupling/writer.rs:GLog::new
src/ports/deltars/coupling/store.rs:GHist::new
src/ports/raftrs/raw_node.rs:GLog::new
src/ports/raftrs/raw_node.rs:GLog::from_log
src/ports/openraft/coupling/gstate.rs:TlHandle::new
src/ports/openraft/coupling/restart.rs:borrow_mut().reset'
found=$(grep -rnoE 'GLog::(<[A-Za-z]+>::)?(new_from|new|from_log)|GHist::new|TlHandle::new|borrow_mut\(\)\.reset' src --include=*.rs | grep -v '^src/protocol/ghost_log_handle.rs' | sed -E 's/^([^:]+):[0-9]+:/\1:/' | sort -u)
if [ "$found" == "$(echo "$allowed" | sort -u)" ]; then echo "fresh/restart sites: as listed ($(echo "$found" | wc -l))"; else echo "fresh/restart sites differ from the list:"; echo "$found"; rc=1; fi
exit $rc
