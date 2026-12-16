#!/usr/bin/env python3
"""Negative controls of Qdrant's agreement log (docs/ghost-log/qdrant/roadmap.md §10, QD9): one mutation of the port
at a time, verified in the full crate (the port depends on the raft-rs port); each must FAIL. The mutation is made in
place and undone, so run it in a clean checkout of its own (it refuses a dirty tree).

  scripts/qdrant/negative_controls.py [--verus PATH] [CONTROL ...]
      (controls: qd9-norecord, qd9-noscope, qd9-incomplete, qd9-otherresult, qd9-vacuity,
                 qd10-stutter, qd10-env, qd10-vacuity,
                 qd12-nostage, qd12-nodrop, qd12-noguard, qd12-quiet, qd12-vacuity,
                 qd12-k2, qd12-k3-finish, qd12-k3-abort, qd12-l10,
                 qd12-mv-start, qd12-mv-finish, qd12-mv-norelated, qd12-mv-vacuity, qd12-touch, qd12-touch-vacuity,
                 qd12-rm-touch, qd12-rm-vacuity,
                 qd12-multi-listing, qd12-related, qd12-multi-vacuity,
                 qd12-mixed-wf, qd12-mixed-listing,
                 qd13-mv-start, qd13-mv-keys, qd13-mv-abort, qd13-mv-vacuity,
                 qd13-w-start, qd13-w-remove, qd13-w-dead, qd13-w-deadscope, qd13-w-vacuity,
                 qd14-nocross, qd14-sentsame, qd14-recvdsame, qd14-rxdrop, qd14-lint,
                 qd18-nopremise, qd18-delete, qd18-otherop, qd18-serviceanswer, qd18-p2, qd18-restart, qd18-init,
                 qd18-vacuity,
                 qd19-create-empty, qd19-create-state, qd19-create-fresh, qd19-drop-named, qd19-drop-pre,
                 qd19-remove-source, qd19-remove-pre, qd19-vacuity)
  A control whose module is LINT runs scripts/io_boundary_lint.py instead of the verifier; it must report the mutation.
"""
import os, re, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
VERUS = os.path.expanduser("~/.local/verus-shim/verus-1211")
ENTRY = "src/ports/qdrant/host/entry.rs"
BRIDGE = "src/ports/qdrant/host/dist_bridge.rs"
EVENTS = "src/ports/qdrant/host/events.rs"
AGREE = "src/ports/qdrant/host/agreement.rs"
DISTLOG = "src/protocol/Qdrant/dist_log.rs"
PLAN = "src/ports/qdrant/csm/state/plan.rs"
COUPLE = "src/ports/qdrant/couple.rs"
MODEL = "src/protocol/Qdrant/model.rs"
SM = "src/ports/qdrant/host/state_machine.rs"
KEYS = "src/ports/qdrant/keys.rs"

# name -> (file, text, replacement, module to verify, what the control shows)
CONTROLS = {
    "qd9-norecord": (ENTRY, "            self.events.borrow_mut().update(el, ());\n        }\n        self.notify_operation(", "        }\n        self.notify_operation(",
        "ports::qdrant::host::entry",
        "the send rule: an answer handed out with no close recorded in the log (the notifier's precondition)"),
    "qd9-noscope": (DISTLOG, "    p.alive && M::scope(c.c, p.node.st, d.o) && (p.pend is None || p.pend == Some(d.o))\n",
        "    p.alive && (p.pend is None || p.pend == Some(d.o))\n",
        "protocol::Qdrant::dist_log",
        "certification: the reading keeps a segment for an operation outside the machine's scope (the handle refuses it)"),
    "qd9-incomplete": (AGREE, "    r is Ok || !(r->Err_0 is ServiceError)\n}", "    true\n}",
        "ports::qdrant::host::agreement",
        "StateMatch: the reading keeps a segment for an application that did not complete (a service error)"),
    "qd9-otherresult": (ENTRY, "let ghost seg = Seg { op: operation, label: reading(m0, operation, result), r: result };",
        "let ghost seg = Seg { op: operation, label: reading(m0, operation, result), r: Ok(true) };",
        "ports::qdrant::host::entry",
        "IOMatch at the send: the answer the log records is not the one handed out"),
    "qd9-vacuity": (BRIDGE, "    (sched, ds)\n}", "    assert(false);\n    (sched, ds)\n}",
        "ports::qdrant::host::dist_bridge",
        "vacuity: the end-to-end theorem's premises do not prove false"),
    # QD18 (roadmap.md §18): the run driven by the entry point, with failed attempts, replays and restarts; P2 and P4
    "qd18-nopremise": (AGREE, "    &&& rp::p1_scope(w, c, o) && rp::p1_premises(w, o) && !rp::p1_deletes(o) && !local_op(o)\n    &&& hview(s) == h ||",
        "    &&& rp::p1_scope(w, c, o) && !rp::p1_deletes(o) && !local_op(o)\n    &&& hview(s) == h ||",
        "ports::qdrant::host::agreement",
        "P1 in the run: a replay without P1's premises at the first state (the witnessed defects L9, E1, E1b, E1c)"),
    "qd18-delete": (AGREE, "    &&& rp::p1_scope(w, c, o) && rp::p1_premises(w, o) && !rp::p1_deletes(o) && !local_op(o)\n    &&& hview(s) == h ||",
        "    &&& rp::p1_scope(w, c, o) && rp::p1_premises(w, o) && !local_op(o)\n    &&& hview(s) == h ||",
        "ports::qdrant::host::agreement",
        "P1 in the run: a replayed deletion read as one application (P1 says nothing of the aliases it leaves)"),
    "qd18-otherop": (DISTLOG, "    p.alive && M::scope(c.c, p.node.st, d.o) && (p.pend is None || p.pend == Some(d.o))\n",
        "    p.alive && M::scope(c.c, p.node.st, d.o)\n",
        "ports::qdrant::host::agreement",
        "P1 in the run: after a failed attempt the reading takes another operation's application"),
    "qd18-serviceanswer": (AGREE, "} else if completed(rs.last().1) { cans(rs.drop_last()).push(rs.last()) }", "} else if true { cans(rs.drop_last()).push(rs.last()) }",
        "ports::qdrant::host::agreement",
        "P4: a service error's answer read as an answer of the spec (it answers an application that did not complete)"),
    "qd18-p2": (AGREE, "    local_op(o) || (op_view_w(w, o) is Some && premises_w(w, op_view_w(w, o).unwrap()))\n", "    true\n",
        "ports::qdrant::host::agreement",
        "P2 along the run: without the refinement's premises on the operations applied"),
    "qd18-restart": (BRIDGE, "    &&& b.persistent == a.persistent && b.toc == a.toc && b.wal == a.wal\n", "    &&& b.wal == a.wal\n",
        "ports::qdrant::host::dist_bridge",
        "the run's steps: a restart that does not keep storage"),
    "qd18-init": (BRIDGE, "    &&& m.host_inv()\n    &&& hview(m.storage()) == cfg.s0\n", "    &&& m.host_inv()\n",
        "ports::qdrant::host::dist_bridge",
        "the run's start: a manager whose storage is not the configuration's start"),
    "qd18-vacuity": (AGREE, "            rp::lemma_shaped_prefix(h.0, a0, j, again, k);\n", "            rp::lemma_shaped_prefix(h.0, a0, j, again, k);\n            assert(false);\n",
        "ports::qdrant::host::agreement",
        "vacuity: a crash during a replay is not excluded by the premises"),
    # QD10 (roadmap.md §11): the event log read as a ticket history of the library
    "qd10-stutter": (EVENTS, "        Label::Stutter => end.0 == start.0,\n", "        Label::Stutter => true,\n",
        "ports::qdrant::host::events",
        "the close certifies the action: an operation read as a stutter that moved the model's state"),
    "qd10-env": (EVENTS, "        MLabel::Env => s_ == s,\n", "        MLabel::Env => s_.0 != s.0,\n",
        "ports::qdrant::host::events",
        "the environment's action must be a stutter (it is certified again after the operation it interleaved)"),
    "qd10-vacuity": (EVENTS, "    theorem_tick_refines::<MP>(h0, mevs(ev), ());\n    lemma_mevs_replay(h0, ev);\n}",
        "    theorem_tick_refines::<MP>(h0, mevs(ev), ());\n    lemma_mevs_replay(h0, ev);\n    assert(false);\n}",
        "ports::qdrant::host::events",
        "vacuity: LogLegal's premises do not prove false"),
    # QD12 (roadmap.md §13): resharding
    "qd12-nostage": (PLAN, "        check_resharding_state(resharding, key, ReshardingStage::WriteHashRingCommitted)?;\n", "",
        "ports::qdrant::csm::state::plan",
        "the plan refines the model's step: a finish that does not check the resharding's key and stage"),
    "qd12-nodrop": (PLAN, "            if state.shards.contains_key(&key.shard_id) {\n                let ghost before = actions@;\n                actions.push(Action::DropShard {\n                    collection: collection.clone(),",
        "            if false {\n                let ghost before = actions@;\n                actions.push(Action::DropShard {\n                    collection: collection.clone(),",
        "ports::qdrant::csm::state::plan",
        "the plan refines the model's step: a finished scale-down that leaves its shard in place"),
    "qd12-noguard": (MODEL, "                                if coll.shards.contains_key(k.shard) ==> has_source(coll.shards[k.shard]) {",
        "                                if true {",
        "protocol::Qdrant::p2",
        "P2 needs guard R2: a finished scale-up whose new shard has no source of truth (K2)"),
    "qd12-quiet": (COUPLE, "    st is Dead && s.collections.contains_key(c) ==> s.collections[c].resharding is None\n}", "    true\n}",
        "ports::qdrant::csm::state::plan",
        "P1's scope is needed: a replica deactivated while a resharding is in progress aborts the resharding, whose replay is not proved"),
    "qd12-vacuity": (PLAN, "                assert(qm::abort_resharding_keep(coll, scope.skip_replica, keep) == Some(cur));",
        "                assert(qm::abort_resharding_keep(coll, scope.skip_replica, keep) == Some(cur));\n                assert(false);",
        "ports::qdrant::csm::state::plan",
        "vacuity: the abort's premises do not prove false"),
    # the leads of QD12 (findings.md): each premise dropped, the plan's refinement must fail where the code lacks the check
    "qd12-k2": (COUPLE, "        m::Dir::Up => coll.shards.contains_key(k.shard) ==> m::has_source(coll.shards[k.shard]),\n", "        m::Dir::Up => true,\n",
        "ports::qdrant::csm::state::plan",
        "K2: without the premise, a finished scale-up whose new shard has no source of truth does not refine the model"),
    "qd12-k3-finish": (COUPLE, "        m::Dir::Down => !qm::names_shard(coll, k.shard),\n", "        m::Dir::Down => true,\n",
        "ports::qdrant::csm::state::plan",
        "K3: without the premise, a finished scale-down that drops a shard a transfer names does not refine the model"),
    "qd12-k3-abort": (COUPLE, "    coll.resharding is Some && k.dir is Up ==> !qm::names_shard(qm::unrelated(coll, k, None), k.shard)\n", "    true\n",
        "ports::qdrant::csm::state::plan",
        "K3: without the premise, an aborted scale-up that drops a shard a transfer names does not refine the model"),
    "qd12-l10": (COUPLE, "        m::Dir::Up => !coll.shards.contains_key(k.shard),\n        m::Dir::Down => m::belongs(coll, k.shard, k.key),\n", "        m::Dir::Up => true,\n        m::Dir::Down => true,\n",
        "ports::qdrant::csm::state::plan",
        "L10: without the premise, a scale-up started onto an existing shard does not refine the model"),
    # QD12-5: resharding transfers (moves)
    "qd12-mv-start": (COUPLE, "        qm::Op::StartMove { c: _, mv } => qm::keeps_sources(coll, qm::start_move_after(coll, mv)),\n", "        qm::Op::StartMove { c: _, mv } => true,\n",
        "ports::qdrant::csm::state::plan",
        "K4: without the premise, a move started onto a shard's last source of truth does not refine the model"),
    "qd12-mv-finish": (COUPLE, "        qm::Op::FinishMove { c: _, mv } => qm::keeps_sources(coll, qm::finish_move_after(coll, mv)),\n", "        qm::Op::FinishMove { c: _, mv } => true,\n",
        "ports::qdrant::csm::state::plan",
        "K5: without the premise, a move finished after its resharding ended (the destination set Dead) does not refine the model"),
    "qd12-mv-norelated": ("src/ports/qdrant/reshard.rs", "            && Some(spec_key(list[i])) != skip\n    &&& forall|t: ShardTransfer| #[trigger] ts.contains(t) && code_related(t, key) && Some(spec_key(t)) != skip\n            ==> exists|i: int| 0 <= i < list.len() && spec_key(#[trigger] list[i]) == spec_key(t)\n",
        "            && Some(spec_key(list[i])) != skip\n",
        "ports::qdrant::reshard",
        "the abort unregisters every related move: a listing that may leave some out is not the model's abort"),
    "qd12-mv-vacuity": (PLAN, "                assert(cur == qm::finish_move_after(collw, move_view(*transfer)));\n                assert(qm::move_step(collw, mop) == Some(cur));",
        "                assert(cur == qm::finish_move_after(collw, move_view(*transfer)));\n                assert(qm::move_step(collw, mop) == Some(cur));\n                assert(false);",
        "ports::qdrant::csm::state::plan",
        "vacuity: a move's finish premises do not prove false"),
    "qd12-touch": (COUPLE, "            state is Dead ==> mv_untouched(coll, shard, peer) || touch_ok(coll, shard, peer) || touch_related(coll, shard, peer),\n",
        "            true,\n",
        "ports::qdrant::csm::state::plan",
        "the premise is needed: a deactivated replica in several moves, or in a move and a transfer, is outside the model's step"),
    "qd12-mixed-wf": (COUPLE, "    &&& coll.resharding is Some ==> abort_wf(coll, coll.resharding.unwrap().k)\n}\n\n/// [QD12-5g] The deactivated replica",
        "}\n\n/// [QD12-5g] The deactivated replica",
        "ports::qdrant::csm::state::plan",
        "premise R2 is needed: without it the abort of a scale-up may drop the shard the replica's transfer names"),
    "qd12-mixed-listing": ("src/ports/qdrant/reshard.rs", "    &&& qm::involved(coll, shard, peer) ==> ord_done(keys, keys.len() as int)\n",
        "",
        "ports::qdrant::reshard",
        "the list names the replica's ordinary transfer: a list that may leave it out is not the model's abort"),
    "qd13-mv-start": (PLAN, "                (r is Ok <==> validate_mv_ok(*transfer, self.peer_address_by_id@, self.collections@[collection])\n                    && self.collections@[collection].resharding is Some),\n",
        "                (r is Ok <==> validate_mv_ok(*transfer, self.peer_address_by_id@, self.collections@[collection])),\n",
        "ports::qdrant::csm::state::plan",
        "P3: a start of a move is rejected with no resharding in progress; an acceptance that leaves this out is not the plan's"),
    "qd13-mv-keys": ("src/ports/qdrant/reshard.rs", "    &&& same_key(st, t.shard_id, to_shard)\n",
        "",
        "ports::qdrant::csm::state::plan",
        "P3: `validate_transfer` rejects two shards under different keys; an acceptance that leaves this out is not its own"),
    "qd13-mv-abort": ("src/ports/qdrant/reshard.rs", "            coll.moves.contains(mv) && (coll.resharding is Some ==> coll.resharding.unwrap().stage.rank() < 1),\n",
        "            coll.moves.contains(mv),\n",
        "ports::qdrant::csm::state::plan",
        "P3: a move's abort is rejected once readers use the new ring; an acceptance that leaves this out is not the plan's"),
    "qd13-mv-vacuity": ("src/ports/qdrant/csm/mod.rs", "                    // metadata stay\n                    let opv = op_view_w(st, *operation).unwrap();\n                    assert(refines_w(st, opv, acts));",
        "                    // metadata stay\n                    let opv = op_view_w(st, *operation).unwrap();\n                    assert(refines_w(st, opv, acts));\n                    assert(false);",
        "ports::qdrant::csm",
        "vacuity: P3's scope for resharding and moves does not prove false"),
    "qd13-w-start": ("src/ports/qdrant/replay.rs", "    &&& start_accepts(s, c, t)\n    &&& forall|w: m::Move| #[trigger] s.collections[c].moves.contains(w) && w.shard == t.shard\n        ==> !(w.from == t.from || w.to == t.from || w.from == t.to || w.to == t.to)\n",
        "    &&& start_accepts(s, c, t)\n",
        "ports::qdrant::replay",
        "P3 with moves registered: `validate_transfer` rejects a start that shares a peer with a move of the shard (verified where the clause is used, `lemma_validate_view_w`)"),
    "qd13-w-remove": (PLAN, "                ==> (r is Ok <==> remove_accepts_w(view(*self), collection@, change_shard(changes@[0]), change_peer(changes@[0]))),\n",
        "                ==> (r is Ok <==> remove_accepts(view(*self), collection@, change_shard(changes@[0]), change_peer(changes@[0]))),\n",
        "ports::qdrant::csm::state::plan",
        "P3 with moves registered: a removal of a replica in a move is rejected once the resharding cannot be aborted"),
    "qd13-w-dead": (PLAN, "                (r is Ok <==> set_accepts_w(view(*self), resolve(*self, op.collection_name@)@, op.shard_id, op.peer_id,\n",
        "                (r is Ok <==> set_accepts(view(*self), resolve(*self, op.collection_name@)@, op.shard_id, op.peer_id,\n",
        "ports::qdrant::csm::state::plan",
        "P3 with a resharding in progress: a deactivation that aborts it is rejected once it cannot be aborted"),
    "qd13-w-deadscope": (PLAN, "                    && op_premises(view(*self), set_op_view(*self, *op))\n                    && dead_plain(view(*self), resolve(*self, op.collection_name@)@, op.shard_id, op.peer_id)) ==>\n",
        "                    && op_premises(view(*self), set_op_view(*self, *op))) ==>\n",
        "ports::qdrant::csm::state::plan",
        "P3's scope for a deactivation is needed: where the replica takes part in other moves, the acceptance is not this one (L12)"),
    "qd13-w-vacuity": ("src/ports/qdrant/csm/mod.rs", "                    // model's step; a deletion takes its aliases, the others touch neither the aliases nor the peers\n                    let opv = op_view_w(st, *operation).unwrap();\n                    assert(refines_w(st, opv, acts));",
        "                    // model's step; a deletion takes its aliases, the others touch neither the aliases nor the peers\n                    let opv = op_view_w(st, *operation).unwrap();\n                    assert(refines_w(st, opv, acts));\n                    assert(false);",
        "ports::qdrant::csm",
        "vacuity: P3's scope for the first slice's operations with moves registered does not prove false"),
    "qd12-touch-vacuity": (PLAN, "                assert(qm::set_outcome(coll0, shard_id, peer_id, st) == Some(fin));",
        "                assert(qm::set_outcome(coll0, shard_id, peer_id, st) == Some(fin));\n                assert(false);",
        "ports::qdrant::csm::state::plan",
        "vacuity: the one-move case's premises do not prove false"),
    "qd12-rm-touch": (COUPLE, "        qm::Op::RemoveReplica { c: _, shard, peer } => mv_untouched(coll, shard, peer) || touch_ok(coll, shard, peer),\n",
        "        qm::Op::RemoveReplica { c: _, shard, peer } => true,\n",
        "ports::qdrant::csm::state::plan",
        "the premise is needed: a removed replica in several moves, or in a move and a transfer, is outside the model's step"),
    "qd12-rm-vacuity": (PLAN, "                assert(qm::remove_outcome(coll0, shard0, peer0) == Some(fin));",
        "                assert(qm::remove_outcome(coll0, shard0, peer0) == Some(fin));\n                assert(false);",
        "ports::qdrant::csm::state::plan",
        "vacuity: the removal's one-move case's premises do not prove false"),
    "qd12-multi-listing": ("src/ports/qdrant/reshard.rs", "    &&& forall|mv: m::Move| #![trigger coll.moves.contains(mv)] coll.moves.contains(mv) && qm::touches(mv, shard, peer)\n        ==> named(keys, keys.len() as int, mv)\n",
        "",
        "ports::qdrant::reshard",
        "the list names every move of the replica: a list that may leave one out is not the model's abort of them all"),
    "qd12-related": (COUPLE, "        ==> m::related(mv, coll.resharding.unwrap().k)\n",
        "        ==> true\n",
        "ports::qdrant::csm::state::plan",
        "the abort-first case needs the replica's moves to be the aborted resharding's: another move stays registered"),
    "qd12-multi-vacuity": (PLAN, "                    lemma_touch_all(coll0, shard_id, peer_id, transfers@, None);",
        "                    lemma_touch_all(coll0, shard_id, peer_id, transfers@, None);\n                    assert(false);",
        "ports::qdrant::csm::state::plan",
        "vacuity: the several-moves case's premises do not prove false"),
    # QD14 (host.md §8): the I/O boundary on the library's records
    "qd14-nocross": (SM, "            self.responses.borrow_mut().cross(seq![(*operation, r)]); // [A24]\n", "",
        "ports::qdrant::host::state_machine",
        "the send wrapper: the notifier is handed an answer the send record does not gain"),
    "qd14-sentsame": (ENTRY, "else { crate::protocol::ghost_log_io::sent_gains(old(self).responses_s()@@, final(self).responses_s()@@, seq![(o, r)]) },",
        "else { crate::protocol::ghost_log_io::sent_same(old(self).responses_s()@@, final(self).responses_s()@@) },",
        "ports::qdrant::host::entry",
        "IOMatch at the step: an application that answers states that it sent nothing"),
    "qd14-recvdsame": (ENTRY, "crate::protocol::ghost_log_io::recvd_gains(old(self).recvd_s()@@, final(self).recvd_s()@@, seq![QIo { entry: *entry, msg: rx_reading(*old(self), *final(self)) }]),",
        "crate::protocol::ghost_log_io::recvd_same(old(self).recvd_s()@@, final(self).recvd_s()@@),",
        "ports::qdrant::host::entry",
        "IOMatch at the step: an application states that it was handed nothing"),
    "qd14-rxdrop": (AGREE, "    if o1.len() > o0.len() { Some(AMsg::Entry { to: m1.events@@.me, idx: o0.len() as int, o: o1[o0.len() as int] }) } else { None }",
        "    None",
        "ports::qdrant::host::entry",
        "rx_inv: the receive record drops the reading of an entry the agreement log took"),
    "qd14-lint": (ENTRY, "        self.persistent.save_if_dirty()?; // [port, QT-H10] `.context(..)` dropped",
        "        proof { self.recvd.borrow_mut().cross(Seq::<QIo>::empty()); } // control: a crossing outside the wrappers\n        self.persistent.save_if_dirty()?; // [port, QT-H10] `.context(..)` dropped",
        "LINT",
        "no way past: the receive record extended outside its wrapper (it verifies: only the lint stands in the way)"),
    # QD19 (roadmap.md §19): the shard-key and peer operations; the model's guards and the plans' premises
    "qd19-create-empty": (MODEL, "                        !coll.shards.contains_key(sh) && shards[sh] != Set::<PeerId>::empty()\n",
        "                        !coll.shards.contains_key(sh)\n",
        "protocol::Qdrant::p2",
        "P2 in the model: a shard key created with a shard that lists no peer (L15: Qdrant's planner accepts it)"),
    "qd19-create-state": (MODEL, "                && (state.active() || state.founding());\n", ";\n",
        "protocol::Qdrant::p2",
        "P2 in the model: a shard key created with replicas in a state that is no source of truth (L16: `Partial`)"),
    "qd19-create-fresh": (KEYS, "    &&& forall|i: int| 0 <= i < op.placement@.len() ==> !st.shards@.contains_key(#[trigger] ((base + i) as ShardId))\n", "",
        "ports::qdrant::keys",
        "the refinement: a new shard key's ids taken by shards under no key (L17: the plan replaces them)"),
    "qd19-drop-named": (MODEL, "                    Some(c1) => if key_unnamed(c1, key) { Some(remove_key(c1, key)) } else { None },",
        "                    Some(c1) => Some(remove_key(c1, key)),",
        "protocol::Qdrant::p2",
        "P2 in the model: a shard key dropped while a registered transfer names one of its shards (K7)"),
    "qd19-drop-pre": (KEYS, "    &&& qm::key_unnamed(coll, skey_id(op.shard_key))\n}", "}",
        "ports::qdrant::csm::state::plan",
        "the refinement: `plan_drop_shard_key` without the premise that no transfer names a shard of the key (K7)"),
    "qd19-remove-source": (MODEL, "        Some(after) => if keeps_sources(coll, after) { Some(after) } else { None },\n        None => None,\n    }\n}\n\n/// A hash-ring commit",
        "        Some(after) => Some(after),\n        None => None,\n    }\n}\n\n/// A hash-ring commit",
        "protocol::Qdrant::p2",
        "P2 in the model: a peer removed while it holds a shard's last source of truth (K6)"),
    "qd19-remove-pre": (KEYS, "        peer_idle(view(s).collections[c], peer)\n        && qm::keeps_sources(view(s).collections[c], qm::without_peer(view(s).collections[c], peer))\n",
        "        peer_idle(view(s).collections[c], peer)\n",
        "ports::qdrant::keys",
        "the refinement: `plan_remove_peer` without the premise that no shard loses its last source (K6)"),
    "qd19-vacuity": (KEYS, "    assert(qa::apply(mid, act_view_p(a).unwrap()) == target);\n}", "    assert(qa::apply(mid, act_view_p(a).unwrap()) == target);\n    assert(false);\n}",
        "ports::qdrant::keys",
        "vacuity: the premises of `RemovePeer`'s refinement do not prove false"),
}

def run(name, verus):
    path, a, b, module, what = CONTROLS[name]
    p = os.path.join(ROOT, path)
    orig = open(p).read()
    assert orig.count(a) == 1, (name, orig.count(a))
    open(p, "w").write(orig.replace(a, b))
    try:
        if module == "LINT":
            r = subprocess.run([sys.executable, "scripts/io_boundary_lint.py"], cwd=ROOT, capture_output=True, text=True)
        else:
            cfg = subprocess.run(["bash", "scripts/verus_cfg.sh", verus], cwd=ROOT, capture_output=True, text=True).stdout.split()
            r = subprocess.run([verus, *cfg, "--crate-type=dylib", "src/lib.rs", "--verify-module", module], cwd=ROOT,
                               capture_output=True, text=True)
    finally:
        open(p, "w").write(orig)
    if module == "LINT":
        print(f"== {name} ({what}): lint exit {r.returncode}; {r.stdout.strip().splitlines()[-1] if r.stdout.strip() else ''}", flush=True)
        for line in r.stdout.splitlines()[:-1]:
            print(f"   {line}", flush=True)
        return r.returncode != 0
    out = r.stdout + r.stderr
    errs = re.findall(r"^error: ([^\n]*)\n\s*--> ([^\n]*)", out, re.M)
    res = re.search(r"verification results:: (\d+) verified, (\d+) errors", out)
    print(f"== {name} ({what}): {res.group(0) if res else 'no result'}", flush=True)
    for e, loc in errs:
        if "aborting" not in e:
            print(f"   {e}  @ {loc}", flush=True)
    return res is not None and int(res.group(2)) > 0

if __name__ == "__main__":
    args = sys.argv[1:]
    verus = VERUS
    if args[:1] == ["--verus"]:
        verus, args = args[1], args[2:]
    if subprocess.run(["git", "status", "--porcelain", "src"], cwd=ROOT, capture_output=True, text=True).stdout.strip():
        sys.exit("src/ has changes: run the controls in a clean checkout")
    ok = all([run(c, verus) for c in (args or CONTROLS)])
    print("all controls fail as expected" if ok else "A CONTROL VERIFIED: the proof does not depend on that obligation")
    sys.exit(0 if ok else 1)
