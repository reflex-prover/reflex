# OpenRaft: verification summary

What is verified, how large it is, and what it rests on: the sizes, the trusted computing base and the
external contracts of the OpenRaft case, in one place. Same layout as
[`raftrs/verification-summary.md`](../raftrs/verification-summary.md). The other documents hold the detail and
stay the authority for it: [`coupling.md`](coupling.md) §2.17 to §2.28 (the channels and the host's door) and
§10 (the rows), [`port-audit.md`](port-audit.md) §10.2 (rows 1 to 27),
[`contract-audit.md`](contract-audit.md) (which rows upstream meets), [`roadmap.md`](roadmap.md) §3 (the gate
and K1 to K13).

Counts are items / lines of definition, computed from the VIR dump of the tree at `c6641b57` (2026-12-05) and
from the source, with the sizes, T6 and §3 brought to the tree of 2026-12-14 (rows 31 and 43 proved, D14
added); §5 says how each number was obtained.

## Sizes

| | Lines |
|---|---:|
| Specification | 1,635 |
| Verified implementation | 10,452 |
| Proof | 25,148 |
| Trusted code (§2, "Size in lines") | 238 |
| To audit for I/O (message readings and wrapper clauses) | 136 |

Non-blank, non-comment lines of this tree, counted by `python3 scripts/locality/paper_table.py` on the tree
of 2026-12-14. *Specification*: the non-proof lines of the specification's files; its safety proof (28,839
lines) is in no row. *Verified implementation*: the executable lines inside `verus!`, outside the unverified
functions. *Proof*: the protocol-side log instance (1,905) and the implementation side (23,243): every
verification line in the ported code (contracts, proof blocks, assertions, ghost variables, the records added
to the ghost log, spec and proof functions) and the port's proof modules. A line that mixes executable code
with an inline ghost argument counts as implementation.

*To audit for I/O*: what a reader checks by hand to know that the records are the real messages. It is the
message readings of §2 (T3, 93 lines; `python3 scripts/locality/message_views.py funcs.json openraft`, over
the VIR dump of the tree) and, for each of the 14 registered I/O wrappers, its signature and the clauses of
its contract that say what a send or receive record gains (43 lines; `python3 scripts/locality/trust_loc.py
openraft --io`, over the wrappers `scripts/io_boundary_lint.py` lists). The forms those clauses use
(`sent_gains`, `recvd_gains` and the others of `ghost_log_io.rs`) are the common library's and are read once.
Not in this figure: the top theorem, whose conclusion is the specification and whose premises are the external
contracts of §3; the instance's interface, one-line definitions that name the specification; and whether an
entrance or exit exists that no wrapper covers, which a count does not answer.

## 1. The claim and the three things under it

What is verified is a port of OpenRaft's `Engine`, the protocol-facing half of its runtime (`CoreProtocol`: the
methods of upstream's `RaftCore` that touch the Engine), the replication stream's request builder and the
heartbeat broadcast. The rest of upstream's runtime is the host: the async tasks, the storage, the state machine,
the network, the replies to clients.

Two theorems, both in `src/ports/openraft/exec_bridge.rs`:

| Theorem | Runs it covers | Conclusion |
|---|---|---|
| `theorem_exec_openraft_pnet` | fresh nodes of one cluster, each call a step of the port, no restart | the segments of the nodes' ghost logs have a schedule along which the safety invariant of the spec (`RaftOR`) holds after every step |
| `theorem_exec_openraft_crash_rec` | the same, with restarts | the same, over the nodes' final logs (what each restart kept, the restart itself, the last life's segments) |

The first is `theorem_exec_openraft` with what each node sent and received read off its I/O records and the
network premise stated on physical messages; the second is `theorem_exec_openraft_crash` over the records, its
network premise still on the messages' spec readings.

The claim is refinement: every run of the nodes has a legal run of the spec, the one the ghost logs replay, with
the same messages sent and received, and the safety invariant holds at every state of that spec run. The
invariant is a statement about the spec run that corresponds to the real one, not about the real nodes' fields.
Safety only: nothing here says a step that started will finish, or that a leader is elected.

What "safety" means is the definition of `RaftSafetyInvariant`
(`src/protocol/RaftOR/refinement_proof/invariants.rs`). That definition is the statement of the claim and is to
be read as such. The rest of the specification is not trusted: its safety is proved, and the code is proved to
follow it.

The claim is about the port: the code in `src/ports/openraft/`. That the port behaves as upstream OpenRaft is not
part of the claim; the evidence for it is separate (`port-audit.md`: the change ledger, upstream's tests, the
differential harness against the pinned original).

| | What it is | Who answers for it | If it is wrong |
|---|---|---|---|
| **Trusted computing base** (§2) | statements nobody checks mechanically: the tools, the library, the message readings, the contracts written for unverified code, and facts assumed inside verified code | us | the theorem may be false of the running code, and nothing reports it |
| **External contracts** (§3) | premises about components outside the verified code: the host runtime, its storage, the network | whoever owns the component | the theorem does not apply to that deployment; the verified code is not at fault |
| **Scope** (§4) | executions the theorem does not speak about | nobody: it is a limit, not an assumption | nothing is claimed there |

## 2. Trusted computing base

| # | Item | Size | How it is checked |
|---|---|---|---|
| T1 | The tools: Verus, Z3, rustc, and the axioms of Verus's standard library | not ours | not by us |
| T2 | The common library's visible definitions (contracts, log rules, tickets, the composition statement) | 102 / 483 (the count of the raft-rs index; the ticket library OpenRaft adds is not counted here) | read once, shared by the cases |
| T3 | The message readings: how a physical message reads as the spec's messages | 19 / 93 | read per case; this is the bridge from real I/O to the model |
| T4 | Platform contracts: std, time and collection operations Verus has no contract for | 34 / 76 in `shims/verus_glue.rs`, and 37 `assume_specification` declarations there | each states library behaviour; listed, read once |
| T5 | Functions of the port whose body is not verified | 39 / 84 | read (below) |
| T6 | Protocol facts assumed inside verified code, not proved: calls of `boundary_row` | 7 rows, 7 call sites | argued in `coupling.md`, not proved in the code (below) |

T4 (34 / 76) and T5 (39 / 84) with the three assumption devices (`boundary_row`, `finding_row`, `o4_pending`:
3 / 6) are the 76 / 166 functions under `src/ports/openraft/` with an `external_body` and the one axiom. `finding_row` and `o4_pending`
have no call left.

T6 is the item raft-rs does not have. `boundary_row(n, b)` is a trusted proof function that returns `b`. 20
calls are live, over 17 rows. 13 calls (10 rows) state a fact about what the host, its storage or the
application did, which somebody outside the verified code answers for; those are external contracts (§3). 7
calls (7 rows) state a fact that nobody outside answers for: it follows, or should follow, from the protocol
and the verified code themselves. Those are T6. On `c6641b57` there were 33 calls and 17 T6 rows; rows 3, 4,
13, 22, 23, 26, 27 and 51 were proved on 2026-12-05 and row 17 became a precondition of the write path; rows
31 and 43 were proved on 2026-12-14, row 43 under a premise that is now an external contract (D14)
(`contract-audit.md` §9).

**T3.** A physical message is one of `PMsg`'s four payload kinds (a vote request, a vote response, a Pre-Vote
reply, an AppendEntries request). `pread` gives its readings as spec messages, one function used at both ends: a
sender records every reading of what it hands out (`closed`), a receiver's reading is one of them (`read_ok`).

| Part | Definitions / lines | What is in it |
|---|---|---|
| the readings (`coupling/wire.rs`) | 5 / 28 | `pread`, `cmd_pmsg`, `seg_comps`, `proj`, `tg` |
| what they use | 14 / 65 | an AppendEntries request as its components (`comp_msg`, `ent_view`: 17 lines); the three vote readings (`vote_req_view`, `vote_resp_view`, `prevote_resp_view`: 14 lines); a membership payload as a configuration change (`mem_view`, `pay_change`, `mem_change`: 18 lines); node id to server index and the term encoding (`rank`, `idx_view`, `enc`); log id accessors; `payload_value` (uninterpreted: the proof holds for any reading of a command's bytes) |

Not every message has a reading fixed by its payload. An AppendEntries reply, a snapshot and its reply, a
refusal's higher vote, a learned commit and a read context are read by the receiver against its own state
(`PMsg::Ann`, `PMsg::Other`). Those readings are not in T3: they are rows of the external contracts (D4, D5).

The state view (`Engine::alpha`, `gview` and what they use) is not in the TCB, for the reason given in
`raftrs/verification-summary.md` §2: the claim is about the spec run and the messages, and the state view does not occur in it.

**T5 by kind.**

| Kind | Items / lines | Which |
|---|---|---|
| the host's tasks as the port calls them | 12 / 27 | the heartbeat workers (`new_host`, `broadcast`), the replication context's notifications (`notify_progress`, `notify_heartbeat_progress`, `notify_storage_error`), the stream's log reader and range (`read_log_entries`, `get_log_id_range`, `backoff_if_enabled`), the inflight queue (`new`, `push`, `drain_acked`, `drain_conflicted`) |
| the host's channels and responders (in `shims/`) | 7 / 11 | `read_accepted`, `read_committed`, `read_commit_then_accepted`; `respond`, `progress_respond`, `core_responder_progress`, `notify_storage_error` |
| constructors, clones, iterators, comparisons | 12 / 17 | `Command::new`, `Command::from`, `EngineConfig::new`, `ChangeMembers::clone`, `iter_commands`, `nodes` (two), `granters`, `ReplicationClosed::new`, `display_lease_info`, the two vote comparisons |
| quorum arithmetic | 4 / 13 | `is_quorum` on three quorum-set types, and the axiom `lemma_quorum_monotone` |
| the leader's clock update | 1 / 13 | `try_update_leader_clock` |
| uninterpreted readings and predicates | 3 / 3 | `payload_value`, `snap_prefix` (a snapshot's content as a log prefix), `published` (what the commit channel carried) |

`is_quorum` and `try_update_leader_clock` are protocol logic with a contract and no verified body; they are the
two entries here that are not glue.

Outside the verified region altogether, and so not in the count: `core/node.rs` (`Node`, the host's door, 45
functions; D1), the `Display`, `Validate` and test code (182 `#[verifier::external]` items), and
the state machine's command type and the client responder queue (`assume_specification` with no contract,
`coupling.md` §2.19).

**T6, first group: the code's own state** (1 row, one call). The row numbers are `port-audit.md` §10.2's (1 to 27) and `coupling.md` §10's.

| Row | Fact assumed | Where | What it serves |
|---|---|---|---|
| 24 | a Pre-Vote winner is still a member | `engine_impl` | the precondition of `elect()` |

Row 24 is about the protocol's state, with no check in the code, and feeds the refinement proof itself:
`elect()` after a Pre-Vote is certified under it.

**Row 24 is not proved, and is not a finding.** The attempt to prove it failed at the commit step, and
`contract-audit.md` §9 recorded a sequence that seemed to reach it false: a node that is a voter of the committed
membership only starts a Pre-Vote round, and a delayed AppendEntries, refused for its lower vote, commits the
membership that removes the node before the round reaches its quorum. Two Engine tests on unmodified upstream
(`scripts/bench/openraft/witness/upstream/run_row24.sh`) show that it does not: a refused request leaves the local
commit where it was, and an accepted one ends the round. The row stays assumed until the commit lemmas carry
these two facts.

Proved on 2026-12-05 and no longer here: rows 3, 13, 22, 23 (three calls), 27 and 51. Proved on 2026-12-14
(`contract-audit.md` §9): row 31 (the winner of an election holds a log), from the invariant as it stood: a
campaigner is a member, a member's membership has a log id, and that id is the log's (`lemma_member_holds_log`);
and row 43 (the conflict updater keeps an entry's matching), with log reversion off: the entry's flag by a new
clause of the leader's invariant (`Leader::no_reversion`), the configuration's by D14.

**T6, second group: what a leader sent agrees with this node's log** (6 rows, one call each).

| Row | Fact assumed | Where |
|---|---|---|
| 5 | the cut a conflicting snapshot forces is at or above the purged prefix and the committed membership | `following_handler` |
| 8 | a snapshot's membership with the committed id is the committed membership | `following_handler` |
| 25 | a conflicting entry lies above the purged prefix and the committed membership | `following_handler` |
| 39 | the request's commit lies in one log with this node's accepted id | `core/protocol` |
| 47 | a snapshot lies in one log with this node's ids (`snap_agree_ok`) | `engine_impl` |
| 59 | a leader's cluster commit of an earlier vote lies within its local commit (the sender's side: the heartbeat's commit) | `core/protocol` |

Five are about what another node sent; row 59 is about this node's own commit when it sends a heartbeat as
leader (the cluster's commit it learned at an earlier vote against its local commit). No outside party answers
for any of them: every node runs the same verified code. Each is a consequence of Raft's safety for a cluster
of correct nodes (a committed entry is in every later leader's log). The per-node proof assumes them at the
receiver instead of deriving them from the cluster's invariant, which only the composition theorem
establishes. So the argument is not closed at these six places. Rows 5, 8 and 25 guard preconditions of the
follower's truncation and install; rows 39, 47 and 59 are used to certify the commit, the snapshot install and
the heartbeat. Rows 5, 8 and 25 cannot be proved from the node's own state: the committed membership may lie
above this node's commit, and that a conflict never cuts it needs the cluster's fact (`contract-audit.md` §9).
Rows 4 and 26 were proved on 2026-12-05 from the request's premises.

A T6 fact that is false on a reachable run makes the theorem vacuous for that run, and nothing reports it.
`contract-audit.md` records that rows 8, 25 and 39 fail on upstream as consequences of findings F-O1 and F-O2
(`findings.md`, `fixes.md`).

**Size in lines: 238.** The bodies of the port's own unverified functions, the code that runs and that Verus
does not check, are 238 lines in 35 functions: spread over 24 files; the largest are `validate_voter_order`
(39), the quorum sets' `is_quorum` (24), the inflight queue (23), `entry/payload.rs` (22),
`display_lease_info` (22), the replication context (20).
Not counted: the specifications of std operations that every case needs (collections, time, shared cells),
here 168 lines in 81 items (`shims/verus_glue.rs`: std, time and collection operations), which state library
behaviour and nothing about this system; and the statements of the port's own unverified functions
(signatures, `requires`, `ensures`). With everything counted, all trusted items of the port (the 21 type
shells state nothing) come to 223 statement lines and 263 body lines. The split is by file:
`shims/verus_glue.rs` is the common part, the rest the port's own; the items were not placed one by one for
this count. The 20 calls of `boundary_row` (7 of them T6) are one line each and are not in these figures. Blank lines,
comment lines and lines holding only a brace are not counted; code outside the `verus!` blocks is not in the
count.

## 3. External contracts

An external contract is something the verified code cannot check and somebody else must keep: the host runtime,
its storage, the network. There are fourteen.

| # | Duty | Owed by | Rows | Formal statement |
|---|---|---|---|---|
| D1 | Build a fresh node and change it only by calling steps of the port through `Node`, one call at a time | host | | `or_rec_run_ok`: `or_fresh`, `or_rec_call`, `timing_ok` (P1) |
| D2 | One cluster: every node gets the same set of node ids and the same initial configuration; exactly one node calls `initialize`, on a fresh store, with that configuration | deployment, host | K1, K2 | `universe() == u`, `init_config == cfg0`; the `requires` of `ghost_init` and `initialize` |
| D3 | The network hands a node only physical messages that some node handed out to it before; loss, duplication, reordering allowed | network | | `pnet_ok` (P2, P3); for runs with restarts `or_cnet_ok` |
| D4 | A message from a peer is well formed, and what the receiver reads in it against its own state is what its sender recorded | network, peers | K29, K32, K36, K44, K47 | `vote_req_ok`, `ae_req_ok`, `append_request_ok`, `snap_req_ok`, `snapshot_request_ok`; rows 32 and 44 at the notification dispatch; `ann_ok` |
| D5 | The replication streams and heartbeat workers report to the leader only what happened: an acknowledgement names an id this leader sent, a heartbeat's credit is the answered request's, a stream's request comes from one state of its leader | host tasks | K34, K49, K57 (and K53, K58, K60 as the contracts of T5's host functions) | rows 34, 49, 57 |
| D6 | The storage executor: commands run in order; a flush is reported only once durable; a reported log io names an id of the leader's log; the three I/O cursors only move forward; the vote is saved before the next command runs, and a vote request leaves after it | host, storage | K3, K4, K11, K28, K35 | row 35; `cursor_le` in `submit_log_io`, `submit_apply`, `submit_snapshot`; for a crash, `out_claims_durable` |
| D7 | A snapshot the state machine built holds applied entries and is not behind the scheduled purge | host's state machine | K46 | row 46 |
| D8 | A restart rebuilds the node from what the crashed one persisted, and the crashed node sent nothing that its store does not cover | host, storage | K13, K41, K42, K54 | `restart_ok` and the `requires` of `ghost_restart`; `or_restart` (`out_claims_durable`, `residue_none`); `or_left` in `or_cnet_ok` |
| D9 | Reads are ReadIndex, the clock is monotone, and the host's read queue holds the reads the spec has pending | host | K6, K48, K50 | row 48 (three calls) |
| D10 | A node campaigns only as a member | host | K10 | the member clause of `elect`, `pre_elect`, `elect_by_leadership_transfer` |
| D11 | What the application hands in is well shaped: one responder per payload, at most one membership entry in a batch, a membership payload only after the previous change is committed and with the own-term barrier or a refinement of the active quorums; a proposed membership is well formed and its quorums meet the active configuration's | host | | the `requires` of `write_entries`, `change_membership`, `append_membership`; rows 17, 55, 56 |
| D12 | Arithmetic room: the log index, the term and a batch stay below `u64::MAX` | host | | `has_room` (every step), `term < u64::MAX` (`elect`, `handle_notification`, `startup`), the batch bound of `write_entries` |
| D13 | A reply is put back in the command queue only with its I/O condition | host | | the `requires` of `postpone_command` |
| D14 | Log reversion stays off in the configuration: `allow_log_reversion` is unset or `false` | host, configuration | K8 | `EngineConfig::no_reversion` in the `requires` of `handle_notification` |

The list was made on 2026-12-05 by reading, from four sources: every clause of the `requires` of the 30
functions behind `Node` (the 22 steps, the release, the five reports, `ghost_init`, `ghost_restart`); every
premise of the two theorems; the 13 live calls of `boundary_row` that are not T6, and row 17, now a precondition of the write path; and K1 to K13 of `roadmap.md` §3. D14 was added on 2026-12-14, when K8 became a `requires`. Each falls under one row, with these exceptions,
which are not contracts:

- **`inv`**, required by every step, is the node's own invariant; it holds as long as D1 does.
- **K7** is gone (fix F-O2). **K9** (no LeaseRead) is the scope (§4). **K8** (`allow_log_reversion` off) was
  scope only until 2026-12-14; it is now stated in the code and is D14.
- **K row 18** (the quorum-loss probe interval is not zero) is a `debug_assert_host!`, which assumes nothing: the
  macro's function has no postcondition. Six such sites exist; the original's debug assertions there are simply
  not checked.

It is less certain than raft-rs's list in two ways. The rows of `coupling.md` §10 that are not a `boundary_row`
call or a `requires` any more (K45, K50b, K52) were not traced to where they went. And `Node` is outside the
verified region: it restates no contract, so nothing checks that a host meets a step's `requires`; in raft-rs the
entry points are themselves verified.

Which theorem needs which: D8 and the crash clauses of D3 and D6 matter only for runs with restarts. The rest
are needed by every run.

**D1. Drive the node only through `Node`.** `Node` (`core/node.rs`) wraps the carrier in a private field; a
host reaches the Engine, its state and its queues through `Node`'s 45 functions and nothing else. A fresh node
enters the model through `ghost_init`. After that each change is one call (`or_rec_call`: the invariant holds
after it, the ghost log grows, what the step received and sent is what its I/O records gained), and the calls of
one node do not overlap (`timing_ok`). Two of `Node`'s functions remain trusted pass-throughs with no contract:
`take_responders_upto` and `take_responders_from`, which take client responders off the node for the host to
answer. Five functions hand out a reference to the node's state with nothing stated about it (`leader_ref`,
`membership_ref`, `server_state`, `io_state`, `earliest_read_deadline`). The performance evaluation's host
(`scripts/bench/openraft/fork/`) does not go through `Node`.

**D2. One cluster.** The set of node ids is fixed (K1): a node id outside it never appears. Every node is built
with that set and the same non-empty initial configuration (`ghost_init`). Exactly one node calls `initialize`,
before any leader, on a store with no accepted io, no membership entry and no cluster commit, with the initial
configuration as its membership (K2). Upstream's documentation allows several nodes to initialize with the same
configuration; that is outside this contract.

**D3. The network.** Without restarts (`pnet_ok`): a physical message a call of node `i` was handed from `src`
was handed out to `i`, the same message, by a call of `src` that returned before. With restarts (`or_cnet_ok`)
the premise is on the messages' spec readings, and adds R0 (`or_left`): the message had left its node, that is,
the host sends what a step handed out at once and a held reply only after the flush report that released it.

**D4. Messages from peers.** The carrier validates none of what a peer sends; the proof takes it as well formed.

- A vote request: an uncommitted vote above term 0 from another node of the cluster, with a well-formed last log
  id (`vote_req_ok`, K29).
- An AppendEntries request: a committed vote above term 0 of another node; log ids well formed, consecutive, at
  most the vote's leader, below `u64::MAX`; a membership entry well formed; the prev at or above the purged
  prefix and the committed membership (`ae_req_ok`, `append_request_ok`, K36). Its ghost read context is supplied
  by `Node` as an arbitrary ghost value.
- A snapshot: a committed vote of another node; its content a log prefix ending at its last id, with ascending
  terms; its membership the content's last configuration entry (`snap_req_ok`, `snapshot_request_ok`, K47).
- A vote or Pre-Vote reply and a refusal's higher vote: from a node of the cluster, consistent with this node's
  own vote (rows 32, 44, assumed at the notification dispatch).
- `ann_ok`: each reading that depends on the receiver's state (a learned commit's term, a read context, an
  acknowledgement, a higher vote, a snapshot) is a component its sender handed out to it.

These hold when every peer runs the verified port and D3 holds; the proof does not derive them from that.

**D5. The leader's helper tasks.** Replication streams and heartbeat workers are host tasks. A
`ReplicationProgress` comes from another node of the cluster and a success names a log id this leader sent (row
34). A `HeartbeatProgress` credits the leader's clock with the sending time of the request the target answered
(row 49; finding F-O3 is a breach of it upstream). A stream's request is built from one state of its leader (row
57). The log reader returns the requested range in order (K53), a heartbeat worker sends the last event its own
leadership broadcast (K58), and a stream reads the commit before the accepted io (K60): these three are the
contracts of unverified functions in T5.

**D6. The storage executor.** The host runs the commands a step queued, in order, postponing only on a
command's condition (K3). It reports a flush only after the write is durable (K3, K4), and the reported log io
names an id of this leader's log (row 35). When it submits an I/O it moves the corresponding cursor forward only
(`submit_log_io`, `submit_apply`, `submit_snapshot`). `SaveVote` finishes before the next command runs (K11), so
a vote request leaves after the vote is on disk (K28); at a crash this is `out_claims_durable`. Entries between
the applied index and a commit stay readable until applied, and a snapshot install is reported only once
durable (K3's last clauses; no formal statement, and upstream broke the first at the pin).

What the node hands its store is recorded and certified. What the store reports back is trusted here, by a
decision of 2026-12-01 (`coupling.md` §2.27).

**D7. Built snapshots.** A snapshot the state machine reports as built ends at or below the commit, at this
log's id for its index (or below the purged index), and is not behind the scheduled purge target (row 46).

**D8. Restart.** The host rebuilds the Engine from its store and calls `ghost_restart` once before `startup`.
The store holds the crashed node's vote, its log up to some length between its durable prefix and its log, a
committed id of that log (K13), and the membership read from the log's last two membership entries (K54); the
node is a voter of the rebuilt membership (K42); nothing is flushed, nothing queued, no role (`restart_ok`,
K41). Two rows at the crash (`or_restart`): a campaign's request that left was covered by the saved vote
(`out_claims_durable`), and no reply left behind a write that never reached the disk (`residue_none`). That the
store holds what the recorded commands wrote is assumed, not derived from the record of commands.

**D9. Reads.** Reads are ReadIndex (`max_quorum_ack_age == 0`) and the clock is monotone, so no acknowledgement
the leader recorded lies after "now" (row 48, K6). Row 48 has three calls. Two state that fact at the point a read is recorded. The third is `boundary_row(48, false)` on the branch that answers a read from a recorded acknowledgement: under the duty that branch is not taken, and the code on it is not verified at all (LeaseRead, scope). The host's pending-read queue answers exactly the queued
reads below a key, each with the log id it was queued with, and holds only reads the spec has pending (K50; the
queue is host code with no contract).

**D10. Members.** A node that campaigns is in its membership or a voter of the committed one (the `requires` of
the three election steps; upstream checks it before electing, K10).

**D11. The application's requests.** `write_entries`: one responder per payload; a batch holds at most one
membership entry (row 17); a membership payload comes only when the effective membership is committed, and
either refines the active configuration's quorums or follows a committed entry of the leader's own term.
`change_membership`: the effective membership has a configuration. `append_membership`: the payload is a
membership. A membership that reaches the leader's append has its nodes in the cluster, non-empty
configurations (row 55), and quorums that meet the active configuration's (row 56: upstream's `next_coherent`
and `validate_append_membership`, in host code, not stated as a postcondition).

**D12. Arithmetic room.** Two indexes of room below `u64::MAX` at every step (`has_room`); the term below
`u64::MAX` where a step may raise it; a client batch fits below `u64::MAX`.

**D13. Postponed replies.** A `Respond` command goes back into the queue only with a condition
(`postpone_command`).

**D14. No log reversion.** `EngineConfig::no_reversion()` is `!self.allow_log_reversion`: the Engine's
configuration, built from the host's `Config` (`get_allow_log_reversion`: unset reads as `false`, the default),
has the flag off. `handle_notification` requires it, because the step that reads the flag is behind it: a
replication result that reports a conflict (`ReplicationHandler::update_progress`, `update_conflicting`). The
per-follower flag (`ProgressData::allow_log_reversion`) is not the host's to keep: it is off by the leader's
invariant (`Leader::no_reversion`, a clause of `Leader::wf`). The one function that sets it,
`ReplicationHandler::allow_next_revert`, requires `!allow`; no verified step calls it, and `Node` has no door
to it. With both off, a conflict never lowers a follower's acknowledged match (row 43, proved). The
configuration is built by an unverified constructor (`EngineConfig::new`, T5) and nothing states that a step
leaves the flag alone across calls, so the premise is per call, as D12's are. The run-time check that a
follower reports no conflict below its acknowledged match (`debug_assert_host!` in `Updater::update_conflicting`)
assumes nothing and is no part of this duty.

## 4. Scope

Not assumptions: places the theorem does not reach (`roadmap.md` §3). One concrete type configuration (node id and
term `u64`, an opaque payload); membership changes within the initial set of node ids; `allow_log_reversion`
off (since 2026-12-14 a stated premise, D14); ReadIndex reads only, no LeaseRead; a restarting learner is outside. The replies to clients leave through
host code and are not covered: no statement here is about what a client is told. The state machine's commands
are recorded but carry no certificate. No liveness.

## 5. Where the numbers come from

The line counts of §2 ("Size in lines"): `python3 scripts/locality/trust_loc.py openraft --own -v` for the
port's own unverified bodies, `python3 scripts/locality/trust_loc.py openraft` for the statement and body
lines; both read the source, with the manifest lint's detection of trusted items.

T3, the message readings: `python3 scripts/locality/message_views.py funcs.json openraft -v` lists the
definitions and their lines; the roots and the files it stays in are in the script. `funcs.json` is
`scripts/locality/parse_vir.py` on a VIR log of the tree.

Computed for this document from the VIR dump of `c6641b57` (the dump the raft-rs index was generated from):

- T4, T5: the functions under `src/ports/openraft/` with `external_body`, and proof functions without a body
  (76 / 166 in all), split by file and by reading each name. T4's 37 is `grep -c assume_specification
  shims/verus_glue.rs`.
- T3: the spec functions under `src/ports/openraft/` reachable from `pread`, `cmd_pmsg`, `seg_comps`, `proj`,
  `tg` in the dump's references.
- T6 and the other rows: `grep boundary_row(` over the port, 20 call sites on `or-t6-43-31` (22 on the merged tree of 2026-12-05); on `c6641b57` there were 33, each read
  at its call site (the fact, the code around it, who could answer for it) and placed in T6's
  first group, T6's second group or a duty of §3.

From reading, not from a tool: the fourteen duties and their sources, T5's kinds, T6's facts, the scope.

Not done: an audit index for OpenRaft (`audit_surface.py` has no case for it), so T2's count is raft-rs's and the
ticket library, the port's scope definitions and its obligations are not sized; the sweep of functions outside
the `verus!` blocks beyond `core/node.rs`.
