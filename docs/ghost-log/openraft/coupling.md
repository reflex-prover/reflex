# openraft: the ghost log and the coupling (O4 design)

Written 2026-10-07, before the work, against the port at `0de40df5` (O3 done, O6 first item done). The method is
raft-rs's A3 (`../raftrs/coupling.md`, `src/ports/raftrs/coupling.rs`); this note records what carries over,
what openraft forces to change, and the order of the work. Roadmap: `roadmap.md` §4 O4; the action table this
design implements is `roadmap.md` §2.

## 0. What carries over unchanged

The spec side is the RaftOR copy and is used as it is: the ghost log entry type (`Recv`, `Tick`, `Set`, `Send`,
`Close`), `LogField`/`LogValue`, `ActionLabel` (including `Flush` and `Restart`), `replay`, `action_holds`,
`log_inv`, `lemma_action_refines_atomic`, `theorem_log_refines` (`src/protocol/RaftOR/ghost_log.rs`) and the
composition (`ghost_log_compose.rs`, `theorem_compose_safety`). Nothing in `src/protocol/RaftOR/` changes in O4,
except where an action turns out to need a widening; such a change follows the roadmap's rule (a widening of the
raft-rs spec, recorded in `../spec/openraft-spec.md`, checked by O9).

The port side follows raft-rs's shape: a ghost log on the executable state; ghost operations `open_recv`,
`open_tick`, `ghost_set`, `ghost_send`, `close_seg` next to the code's statements; a state view `α` with
`coupled: replay(log) == α(exec)`; frozen views for the state the spec keeps and the code does not; E1 for every
message the code outputs; certificates for the durable state; every entry point `requires inv` and
`ensures inv`. All instrumentation is a pure addition (diff-2, §6).

## 1. Where the ghost state lives

On `RaftState`, not on the Engine (decided at O4-1): since TO3 the handlers are associated functions that receive
the Engine's fields one by one (`config`, `state`, `output`, `leader`, ...), and every handler that changes
protocol state receives `state`, so the ghost operations are `RaftState` methods. The fields are wrapped in one
port-own struct, `coupling::gstate::GhostState`, held in the one added field `RaftState::gs` (`ghost` is a Verus
keyword): `RaftState` derives `Debug` and `PartialEq`, which `Ghost` does not implement, and the wrapper's are
written by hand outside `verus!` (it prints as a marker and never makes two states differ). The field is added by
the seed's `O4` table (`scripts/port_openraft_o4.py`, which runs last, after TO3); `RaftState::new` initializes
it, and the tests' `..Default::default()` literals pick it up unchanged. `α` and `inv` stay Engine-level spec
functions, since `α` reads the leader and the candidate.

| Ghost field | Content |
|---|---|
| `log: Ghost<Seq<Entry>>` | the ghost log (spec entries) |
| `c: Ghost<LConstants>` | `my_id = rank(config.id)`, `servers` = the rank space, `init_config` = the initial voters' ranks |
| `universe: Ghost<Seq<u64>>` | the static node set in rank order (K1); `rank(n)` is the position |
| `log_g: Ghost<Seq<LLogEntry>>` | the shadow log: the spec entries (term, value, change) of every index the node holds (§2.1) |
| `voted_g: Ghost<bool>`, `voted_for_g: Ghost<int>` | the spec's grant record (`has_voted`, `voted_for`, §2.3); two fields, because the spec keeps `voted_for` when `has_voted` drops |
| `votes_g: Ghost<Set<int>>`, `match_g`, `next_g: Ghost<Map<u64, u64>>` | the spec's per-role records. The spec keeps them across role changes (`LTimeout` keeps `match_index`, `LBecomeLeader` empties it), so a view of `Candidate.progress`/`Leader.progress` would agree only while in the role: they are ghost, as in raft-rs, and `role_ok` ties them to the code's progress while in the role (V1, V2, V3) |
| `sent_g: Ghost<int>` | S8's `sent_len`: the longest prefix sent under the current leader id |
| `reads_g`, `served_g` | S7's read queue and retired contexts (the carrier's `pending_reads`, §2.6); on `RaftState` too, so §7's question is settled |
| `durable`, `pending` | the persistence certificates (§4; added at O4-6) |

`Engine::new` is a trusted boundary constructor (T12). A fresh node enters the model through `Engine::ghost_init`
(port-own, a pure addition the host calls once after `Engine::new` on a fresh store, with the static node set): it
closes `Tick, Set(Config), Close(LoadConfig)` on the empty log, raft-rs's `load_config`. Its preconditions are the
fresh state (no role, the initial vote at term 0, no log, nothing committed, accepted or flushed): a K row. Because
the term-0 ballots read as term 0 (§2.2) and index 0 is outside the view (§2.1), `initialize` is then a stutter of
the view. A restarted node enters through `startup` (LRestart from a certificate, O4-6).

## 2. The state view α

`α(eng)`: the spec state `LState`, in the one format of `theory/contract-framework.md` §8.4. StateMatch is
`Engine::coupled`: `replay(glog) == alpha()`. Each field of the view has one source: the code (`[code]`: executable
fields, read through the K constants) or the replay of the ghost log (`[replay]`: the fields the code does not
determine). `Engine::replay_fields_inv` ties the replay's fields to the code, one `tie_<field>` each.

The table is generated: `python3 scripts/statematch_lint.py openraft --table`. The script checks the format too.

| `LState` field | Source | View reads | Tie | Clauses, when, relation |
|---|---|---|---|---|
| `current_term` | code | `state.term_view()` | | |
| `role` | code | `role` | | |
| `has_voted` | replay | `replay(state.glog()).has_voted` | `tie_has_voted`: `true` | when: -; relation: true. reason: `has_voted` has no clause of its own; it is the condition of `tie_voted_for`. |
| `voted_for` | replay | `replay(state.glog()).voted_for` | `tie_voted_for`: `self.state.grant_ok(s)` | `grant_ok`: the grant names the vote's node. when: `has_voted`; relation: eq. |
| `log` | replay | `replay(state.glog()).log` | `tie_log`: `&&& self.state.log_ids_agree(s) &&& self.state.log_term_bound(s) &&& self.state.mem_ok(s) &&& self.noop_e(s) &&& self.leader_held_ok(s)` | - `log_ids_agree`: the length is the last index; the term of every held position. when: always; relation: eq, window-eq. - `log_term_bound`: terms at most the code's term. when: always; relation: le. - `mem_ok`: the membership state is the log's configuration entries. when: always; relation: eq at two positions, window. - `noop_e`: the leader's blank entry's term. when: Leader; relation: eq at one position. - `leader_held_ok`: a follower's matching is in the log at its term. when: Leader; relation: eq at one position. Named here, held elsewhere: `acc_ok`'s term clause (the term at the accepted index), under `tie_accepted`, from which it cannot be split; `noop_in`, which holds between steps only, in `inv`. The entries' values and the purged positions have no clause. |
| `commit_index` | code | `state.commit_view()` | | |
| `votes_granted` | replay | `replay(state.glog()).votes_granted` | `tie_votes_granted`: `self.tally_ok(s)` | `tally_ok`: this node's vote and every voter the candidate's progress marks granted. when: Candidate; relation: subset. |
| `match_index` | replay | `replay(state.glog()).match_index` | `tie_match_index`: `self.leader_match_ok(s)` | `leader_match_ok`. when: Leader; relation: le. |
| `next_index` | replay | `replay(state.glog()).next_index` | `tie_next_index`: `true` | when: -; relation: true. reason: no clause connects `next_index` to the code (the leader's `Inflight` is not tied). |
| `config` | code | `state.active_conf().0` | | |
| `outgoing` | code | `state.active_conf().1` | | |
| `conf_index` | code | `state.eff_index()` | | |
| `conf_committed` | code | `state.com_index()` | | |
| `accepted` | replay | `replay(state.glog()).accepted` | `tie_accepted`: `self.acc_ok_e(s)` | `acc_ok_e`: at a leader the log's length, elsewhere the accepted io's index (`acc_ok`). when: by role; relation: eq. It carries a code clause (`lead_io_ok`) and a clause about `log` (`acc_ok`'s term at the accepted index). |
| `durable_len` | replay | `replay(state.glog()).durable_len` | `tie_durable_len`: `self.leader_durable_ok(s)` | `leader_durable_ok`. when: Leader; relation: le. |
| `sent_len` | replay | `replay(state.glog()).sent_len` | `tie_sent_len`: `true` | when: -; relation: true. reason: no clause connects `sent_len` to the code. |
| `pending_reads` | replay | `replay(state.glog()).pending_reads` | `tie_pending_reads`: `self.clock_ok(s)` | `clock_ok`: a node whose clock passed a read's key acknowledged it. when: Leader; relation: subset. |
| `served_ctxs` | replay | `replay(state.glog()).served_ctxs` | `tie_served_ctxs`: `true` | when: -; relation: true. reason: the code keeps no record of the served contexts (`ctx_ok` bounds them by the AUX counter only, a shape clause). |

How the code fields read (§2.2 to §2.4, §2.13): `term_view` is `enc` of the vote's leader id; the role is whether
`leader` or `candidate` is `Some`; the commit, the effective and the committed membership are their log ids' indexes;
the configuration is the effective membership through the universe, or the initial one (K) before any.

The replay's own shape is `replay_shape_inv` (terms in order, the durable prefix inside the log, the read contexts);
it names no executable field. How the format was reached: §2.15. The sections below predate it: where they say
`log_g`, `voted_g` and the other mirrors, read the replay's field.

### 2.1 The shadow log

The Engine holds only log ids (`state.log_ids`, one key id per leader); the entries are in the host's storage,
written by the `AppendEntries` command. The spec's log is a sequence of entries with values. `log_g` is the ghost
copy of the entries the node holds:

- the coupling clause **log ids agree**: `|log_g| == next_index(state.log_ids.last)` and, at every index `i`
  above the purged id, `log_g[i].term == enc(log_ids.at(i).leader_id)` (`LogIdList::at_spec`, to be written;
  O3 left it open);
- the purged prefix is kept in `log_g` (raft-rs A10's device: purge and snapshot are invisible to the view);
- `log_g` changes only where the log ids change: `leader_append_entries` and `do_append_entries` extend it with
  the entries' views (`payload_view`, an injective view of `EntryPayload` to `(value, change)`; a membership
  payload outside the gate reads as `NoChange` with a learner-only body, as the roadmap's table says),
  `truncate_logs` and the snapshot install cut it;
- the storage holds exactly `log_g`'s values: a host contract (K3 gains the clause; the executor is not ported).

### 2.2 Terms through `enc`

`enc` needs the static universe (K1): `rank(N)` is `N`'s position in `universe` (the number of its ids below
`N`, raft-rs's `rankidx`; `universe` is a `Set<u64>`). The term-0 ballots all read as 0: `enc(0, N) = 0`. Every
node starts with the vote `(0, self)`, which must read as the initial term, and no election produces a term-0
ballot (a campaign is at `T + 1`); `initialize`'s committed `(0, self)` is the only other one. So `enc` is an order
embedding above term 0 and monotone everywhere (`lemma_enc_order`, `coupling/rank.rs`). The vote order and `enc` agree:
`lemma_enc_order` (a leader-id comparison is the integer comparison of the encodings) is proved once, from the
lexicographic specification O3 gave the leader id. A log id `(leader, index)` views as the spec term
`enc(leader)` at `index`. The S2 widening (`LTimeout` to any higher term) is what lets `elect` jump from
`enc(T, M)` to `enc(T + 1, self)`.

### 2.3 The vote and the grant record

openraft's `vote` is the one field for "the leader I follow", "my candidacy" and "the vote I granted": it is
overwritten by an adopted higher vote in a response and by AppendEntries. The spec's `has_voted`/`voted_for` is
"granted at this term". `grant_g` is set when `handle_vote_req` grants, cleared when the term changes; the
coupling clause is: if `grant_g == Some(c)` then `enc(vote.leader_id)`'s term is the current term and `vote`
names `c` (or the node has since committed that vote). A committed vote makes the node a follower of that leader
(or the leader), which the spec reads as `LStepDown` into the same term.

### 2.4 Two committed indexes

openraft keeps the cluster's committed id (`io_state.cluster_committed`, what a quorum accepted) and the local
one (`apply_progress.accepted`, capped by what this node has accepted and may apply). The spec has one
`commit_index`. It is the local one: the leader's `LAdvanceCommitIndex` closes where the local id advances. When
the cluster id advances first (the leader has not flushed its own entries yet), no spec step happens; the step
closes later, when the flush lets the local id catch up (`handle_local_io` → `update_local_progress`). This is
S8's "the leader counts itself only up to its durable index", and it is where B rows 12 and 21 (the commit rule)
are discharged.

### 2.5 Messages and E1

The Engine does not send: it returns a `VoteResponse` from `handle_vote_req`, and it outputs commands. E1 is
stated on the commands, at the Engine boundary:

| Output | Spec message components |
|---|---|
| `SendVote { vote_req }` | one `RequestVote` per voter but self (`enc` term, rank, last log index and term) |
| `SendPreVote` | `CommitInfo` with commit 0/0 (S1: Pre-Vote is invisible), or nothing |
| the returned `VoteResponse` | `VoteResponse` (grant or refusal); a refusal carrying a higher vote also reads as `CommitInfo` |
| `Respond` to an AppendEntries | `AppendResponse` |
| `Replicate { target, req }` | none at the command: the stream builds its requests later; the messages are recorded eagerly (§2.7) |
| `BroadcastHeartbeat` | none at the command: recorded eagerly (§2.7) |
| `ReplicateSnapshot` | the snapshot message (`LSendSnapshot`) |
| `BroadcastTransferLeader` | none (a zero-component message, S1) |

Inputs: `handle_vote_req`, `handle_vote_resp`, `handle_pre_vote_*`, `handle_append_entries`,
`handle_install_full_snapshot`, and, through the carrier, the replication progress notifications
(`update_matching`, `update_conflicting`: the `AppendResponse` received). Each opens a `Recv` group for the
message it handles; a k-entry segment is k components, as in raft-rs.

### 2.6 What lives in the carrier

`core/protocol.rs` (the lifted `RaftCore` decisions) holds the read queue (`pending_reads`), the tick, and the
notification dispatch. Its methods are entry points too: `handle_tick_election` (`LTimeout` via `elect`), the read
path (`LReadRequest`, `LReadRecvAck`, `LReadAnswer`, S7), `handle_local_io` (`LFlush`, and the deferred
`LAdvanceCommitIndex` of §2.4), `handle_notification` (dispatch). The carrier's ghost fields are the read ones;
the rest stay on the Engine.

### 2.7 The replication streams (O4-3; corrects §2.5's `Replicate` and `BroadcastHeartbeat` rows)

Written 2026-10-07, before O4-3, after reading the host side (`replication/stream_state.rs`,
`core/heartbeat/worker.rs`, `core/raft_core.rs` `run_engine_commands`/`run_command`, `raft_state/io_state.rs`).

**What the code does.** The Engine never builds an AppendEntries. `Replicate { target, req }` hands a stream a
payload: `Probe { log_id_range }` (one bounded range) or `LogsSince { prev }` (pipeline mode: everything after
`prev`, unbounded). The stream task builds each request itself (`next_request`): it waits until the published
*submitted* log id (`io_submitted_rx`, published at the end of each core loop iteration, after the commands ran)
passes `prev`, reads the entries from storage, checks that the published *accepted* io still names its leader
(`leader_changed`), and then reads `leader_commit` from the published committed id (`committed_rx`, set by
`ReplicateCommitted`, which the Engine pushes whenever the cluster-committed id advances). A heartbeat worker sends
`(vote, prev = matching, no entry, leader_commit)` from a `HeartbeatEvent` the core builds from the current state.
So §2.5's "`Replicate` = the range `(prev, last]`" is wrong for `LogsSince`, and the commit a request carries is not
known when the command is pushed.

**Decision: eager sends.** While the node leads, after every step that changes its log or its commit index (the
blank entry at establishment, every client batch, every commit advance), the Engine's ghost log records every
message a stream or worker could build from the current state: per follower `f != self` and per `i <= |log|` a
heartbeat (prev `i`, no entry, the commit index), and per `i < |log|` an append (prev `i`, entry `i + 1`, the commit
index). (Revised by §2.8 and S6': the components carry commit 0, and the commit travels in heartbeats `(0, none,
k)` for every committed `k`.) The invariant gains `sends_ok`: while leading, all of these are recorded for the current log and commit.
Recording a message before the network carries it, or one it never carries, only adds behaviors, so it is sound for
safety. It raises `sent_len` to `|log|`, which is what openraft does anyway (a stream sends submitted, unflushed
entries; S8). The ghost cost is quadratic and has no executable counterpart.

**K5 (host): what a stream sends.** [Retired by O10-14 and O10-15: for a replication stream the entries half is a
theorem (§2.12, `lemma_stream_sent` under K rows 53 and 57) and the commit half is O4-8's (K row 52, finding row 3); for
a heartbeat worker both halves are a theorem (§2.14, `lemma_hb_sent` under K row 58 and boundary row 59). The text
below is the original argument.] Every
AppendEntries a stream or heartbeat worker sends, split into one component
per entry, was recorded up to its commit: some step boundary of this node's leadership under the request's vote had
the components' entries and `prev` in the log and a commit index at least `leader_commit`, whose leader is at most
the request's (a commit is a log id of the sender's log). The argument from the code: the core
runs the commands in order (only a postponed `Respond` is overtaken), so `ReplicateCommitted` is published in step
order and before the next loop end publishes the submitted id; a stream reads the submitted id, then the entries,
then the commit; so the commit it reads is at least the commit at the step that appended its last entry, and every
later commit was recorded with that entry in the log (the leader's log only grows).

**A request's commit may lag (benign).** The published commit lags the leader's: at the start of a term it still
holds the commit this node published in an earlier term (or none), while the node's own commit index may be higher
(it learned commits as a follower). So a stream pairs entries with a commit at most the one recorded with them,
not equal to it, and K5 is stated that way: every component `(prev, entry, c)` has a recorded message
`(prev, entry, L)` with `L >= c`. The follower side (O4-4) then reads the request as that recorded message; its
step commits `min(accepted, c)`, possibly less than the spec's lower bound `min(L, payload end)` (raft-rs's rule,
which A9's membership argument uses). Relaxing that lower bound for a payload without a configuration change is a
widening of the RaftOR copy, decided at O4-4 against the membership proof.

**Gap in K5 (candidate F-O1, not confirmed; `findings.md`).** The stream's last check that its leader is still current
(`leader_changed`, on the accepted io) and its read of `committed_rx` are not synchronized with the core. If the
stream is paused between them while this node steps down, its term-`t` log suffix is overwritten under another
leader (`t + 1`), and it is elected again (`t + 2`) and commits, the stream reads a term-`t + 2` commit and sends it
with term-`t` entries. A follower still at vote `t` accepts the request and computes its local commit as
`min(accepted, leader_commit)` in log-id order (`io_state.rs` `do_calculate_local_committed`); the term-`t` entry is
the smaller one, so the follower commits it although the cluster overwrote it. The closed streams are not joined
(`close_replication` drops the senders and joins in a detached task), so nothing bounds the pause. K5 cannot be
justified for this window and is not stated for it: the eager sends never record a term-`t` message with a later
commit, and the follower's step (O4-4) will need it. A witness on upstream (a pause injected at that point, then the
election sequence) comes before anything is reported. The heartbeat worker is not affected: the core builds its event
under a session check and the old workers' event channels are closed on step-down.

### 2.8 The follower's side of a request (O4-4)

Written 2026-10-07, before O4-4, after reading `Engine::handle_append_entries`/`append_entries`,
`FollowingHandler::{ensure_log_consecutive, append_entries, do_append_entries, truncate_logs}` and the carrier's
`handle_append_entries_request`.

**What the code does.** A request `(vote V, prev P, entries e_1..e_k, leader_commit c)` is handled in two calls.
`Engine::handle_append_entries` adopts `V` (`update_vote`; a lower vote is refused), checks `P` against the log
(`ensure_log_consecutive`: a mismatch truncates the log at `P`'s index and refuses), accepts the io
`(V, max(P, e_k))`, truncates at the first conflicting entry and appends the rest, and queues the reply until the
io is flushed (`Respond` with `IOFlushed`). The carrier then calls `update_committed(LogIOId(V, c))`, whatever the
outcome: the local commit becomes `min(accepted, cluster committed)` in log-id order, when the accepted io's vote
is at least the cluster commit's.

**The spec steps.** The request is `k` components (one per entry, raft-rs's rule), the `i`-th the message
`(P + i - 1, e_i)`; an empty request is one component at `P` with no entry. `handle_append_entries` closes, in a
`Recv` group per component: `LFollowerAppendEntries` for each (the step-down to `V`'s term folded into the first;
an entry present at the same term kept, a conflicting suffix cut: H1/H2), or one `LRejectAppendEntries` for a
refusal (S3: with the cut at `P`, and an `LStepDown` before it when `V`'s term is higher). The commit is one more
step at the carrier, `LFollowerHeartbeat` on the message `(0, no entry, c)`: the commit moves within
`[commit, min(c, accepted)]` (S6). The follower's replies are the spec's `AppendResponse`s these steps send.
[O10-13 T7b, 2026-10-28] The split is a stated proposition, not a reading of the proof: `batch_map(u, V, seg, t0)`
(follow.rs) is the sequence of the request's spec components, and `append_entries` ensures that the log's receives
(`recvs_of`, the library's projection of the `Recv` records in order) grew by exactly `ae_recvs(.., r)`: the first
component alone for a refused vote; the step-down's receive (when the term rose) then the first component for a
conflict; the step-down's receive then `batch_map` for an accept (`lemma_batch_map`: `ghost_accept_comps` records
one segment per component, each opened by `Recv` of that component). `handle_append_entries` states the same
against the queued reply's outcome.

**What the components carry, and the sends they need (revises §2.7).** A component's commit cannot be the
request's `c` in general: the leader's eager record would have to hold `(P + i - 1, e_i, c)` for the lagging `c`
of a term's start, which the spec forbade for an entry (an entry carried the leader's commit itself). S6' lifts
that for an entry without a configuration change, and lets the follower's append leave the commit alone. So the
components carry the commit 0, and the leader's eager record changes to: per follower, the entries `(i, e_{i+1},
0)` for `i < |log|`, the empty components `(i, none, 0)` for `i <= |log|`, and the commit heartbeats
`(0, none, k)` for every `k <= commit`. The commit heartbeats cover any `c` the leader ever published in this
term or an earlier one (a published commit was this node's commit, which never decreases). K5 then says: every
request a stream or worker of this node sends at vote `V` has its components among the leader's records at `V`,
and its commit `c` is a log id of the leader's log at some record (so `c.leader <= V` and `c.index <= commit`).
F-O1 is the window where the second half fails (`findings.md`).

**The follower's coupling.** The accepted prefix (S6) is coupled: `accepted_g` is the index of
`io_state.log_progress.accepted`'s log id when it is a log io of the current vote, else 0 (§2's table). The commit
bound needs the code's `min` in log-id order to be the `min` in index order, which holds when `accepted` and `c`
are log ids of one leader's log: the accepted io's log id is (a log id the leader sent, K5), `c` is a log id of the
leader's log at a commit (K5's second half). B rows 4 (a membership entry from the leader lies above the effective
one: outside the static gate, a gate row), 25 (a conflict lies above the purged prefix and the committed
membership: S4 and the commit's place in the log), 26 (the batch continues the truncated log) and 27 (truncation
keeps `wf`) follow from this coupling, and B row 21 (the commit rule at the follower) from the bound above. Their
`boundary_row` calls remain, so the code still trusts them (§3).

**Order.** (a) Revise the eager sends (and `sends_ok`) to the shapes above; (b) the refusal paths (lower vote,
conflicting prev); (c) the accept path, one component at a time; (d) the commit at the carrier.

### 2.9 The commit at the carrier (O4-4 (d))

Written 2026-10-07, revised 2026-10-08 when the step was recorded.

**What the code does.** After every request, accepted or refused, the carrier calls
`update_committed(LogIOId(V, c))` with the request's vote and commit. The cluster commit `C` becomes the greater of
itself and `(V, c)` (vote first, then log id); the local commit `L` becomes the greater of itself and
`min(a, C.log_id)` in log-id order, where `a` is the accepted io's log id, provided the accepted io's vote is at
least `C`'s. This runs on a leader too: a leader that has not committed at its own term still holds the cluster
commit it had as a follower, and an older leader's refused request can raise it (`findings.md`).

**The spec step.** When the commit index moves, `LLearnCommit` on the share `CommitInfo(term of C's vote, new
commit, its entry's term)`. Every leader now shares each committed position as part of its eager sends
(`sends_ok`'s third clause, `LShareCommit`, a broadcast), so the share is among the sends of `C`'s vote's leader:
that is K5's second half (a stream's commit at vote `V` is a commit `V`'s leader published). `LLearnCommit` needs
the learned position's entry in the local log at the shared term, and, at a leader, a position of an earlier term
and no configuration entry (S10, `openraft-spec.md`).

**What the step needs.**
- `min` in log-id order is `min` by index: the cluster commit's and the accepted io's log ids lie in one ascending
  log. For a node that is not a leader it is an invariant (`cc_ok`), kept by B row 40 at an accept and by B row 39
  at the commit step (the request's commit lies in one log with the accepted id). A leader's cluster commit may be
  an earlier leader's; that it lies in the leader's log is leader completeness, which the leader cannot check, so
  B row 39 states it for a leader.
- The new commit is a log id of the log: the accepted id is one (`acc_ok`; a leader's is its last log id,
  `lead_io_ok`), and so is the cluster commit's at or below it.
- A leader's new commit is of an earlier term: its own cluster commit is within its commit (`lead_cc_e`), so a move
  comes from an earlier vote's cluster commit, whose log id is of a leader at most that vote's (`cc_lid_le`).
- A follower's commit does not move on an older cluster commit unless an accept at the current vote is still to be
  followed by its commit step (`cc_vote_e`, owed between `append_entries` and `update_committed`: `inv_owed`).
- [B row 24, 2026-12-14] Nor does it move on a cluster commit of the accepted io's own vote that the step leaves
  as it was: the local commit already is at least the smaller of the two log ids (`commit_not_due`, a clause of
  `cc_vote_ok`). And a request at the current vote was accepted, which closed any Pre-Vote round (`inv_owed`). So
  under an open round, at a node that is not a leader, the commit step is a refused request's and moves the commit
  at index 0 at most; the node stays a member (`lemma_learn_round`), which keeps `Engine::round_member`: an open
  Pre-Vote round of a node that is not a leader belongs to a node of the effective membership or a voter of the
  committed one. `elect` after a Pre-Vote quorum reads it (`contract-audit.md` §9).

F-O1 breaks B row 39 and K5's second half: a stream at `V` that reads a later leader's commit sends a `c` outside
`V`'s log.

### 2.10 Restart and leader restore (O4-6)

> [fix, F-O2, branch `openraft-fix`, 2026-11-02] Superseded for the resume: upstream's fix #2236 is ported, `startup`
> no longer restores a leader. Every node restarts as a follower (`ghost_restart` records `LRestart` with `resume`
> false); a former leader's vote is demoted in memory and, with leader restore on, it campaigns. The invariant
> allows the demoted vote below the stored one (`verus_glue::io_demoted`); K7 and finding rows 1 and 2 are gone
> (`fixes.md`, F-O2). The text below describes the resume as it was built.

Written 2026-10-08, after reading `Engine::startup`, `storage/helper.rs` `get_initial_state`, `IOState::new`,
`Leader::new` and `become_leader`.

**What the code does.** After a crash the host rebuilds the Engine from storage: the log ids of the persisted log,
the persisted vote, the commit index from the persisted committed id and the state machine's applied id, the
accepted io `IOId::new(vote)` (no log id), no cluster commit. `startup` then restores the node as leader when the
persisted vote is committed, names this node, the node is a voter and `enable_leader_restore` is on (the default):
`update_internal_server_state` makes a `Leader` with the same vote. `Leader::new` sets `noop_log_id` to the first
log id of this leader in the log if there is one, so no blank entry is appended; otherwise a blank entry is
appended at the next index under the same leader id.

**The spec step.** `LRestart(resume, new_commit)` (S8): the durable vote and the durable log prefix survive, the
commit becomes `new_commit`. Resuming as leader needs `sent_len <= durable_len` (everything sent under this leader
id is durable), `commit_index <= durable_len`, and `new_commit == commit_index`.

**The coupling.** The host calls `ghost_restart(prev)` once, between rebuilding the Engine and `startup`, with the
previous incarnation's Engine as a ghost (its invariant held); a K row states the rebuilt state in terms of it.
`ghost_restart` records `LRestart` with `resume` the decision `startup` will take, and leaves an invariant that
`startup` turns into `inv` (`startup` then records what `become_leader` does, as `establish_leader` does).

**What we expect the verifier to stop on.** Three of the resume guard's clauses have no counterpart in the code:
1. `sent_len <= durable_len`: the streams send entries that are submitted, not flushed (`stream_state.rs`
   `get_log_id_range` reads `io_submitted`). This is K7's lead.
2. `commit_index <= durable_len`: the leader counts itself only up to its flushed log id, but a quorum need not
   include it, so the leader can commit entries it has not flushed. After a crash it restores under the same leader
   id with those entries gone, and its next entries reuse their log ids. If this holds, the K7 lead reaches
   committed entries, not just uncommitted ones.
3. `new_commit == commit_index`: the rebuilt commit index comes from the persisted committed id and the applied id,
   which may lag. This one is the spec being strict (a leader that resumes with a smaller commit index recounts
   it); it is recorded and decided when it is met.
Each is written as a finding row at `ghost_restart`, not as a trusted assumption, until a witness on upstream
decides it.

**What the verifier said (2026-10-08).** With the rows in place `ghost_restart` verifies. Removing finding row 1
(`sent_len <= durable_len`) makes the `LRestart` guard fail; so does removing finding row 2 (`new_commit ==
commit_index`). Clause 2 above needs no row of its own: K13 (the rebuilt commit is within the durable prefix) and
row 2 give it, so a leader that committed entries it had not flushed shows up as row 2 failing (its rebuilt commit
is then smaller than the old one). The resume as leader of a committed vote naming this node is pending row 9 (an
invariant to add in part 2; the term-0 case after `initialize` is open, §7).

**Part 2: the restored leader (2026-10-08).** Three pieces.
- *Pending row 9 is an invariant now.* `roles_ok` gains: a committed vote naming this node above term 0 means the
  Engine has a leader. Only `establish_leader` commits such a vote, and a leader goes only when the vote changes. At
  a restart that resumes, the crashed incarnation therefore had a leader, and its spec role was `Leader`. Two
  premises are new host facts, K row 42. The rebuilt membership has this node as a voter (static voters, as
  boundary row 30). This makes a follower restart fall outside the clause: if the vote were such a vote, `startup`
  would resume. The restored vote is also not `initialize`'s term-0 ballot (the §7 decision below).
- *Between `ghost_restart` and `startup`.* A resume leaves `inv_resume`. This is the invariant at spec role
  `Leader` with no Engine leader yet: every clause that does not read the leader holds, plus what a new leader's
  clauses need. That is no cluster commit, the accepted prefix is the log, the accepted io is the vote's, the term
  is above 0, and there is a last log id. `lemma_restart_leader` proves it. The streams' recorded sends survive the
  shrink to the durable prefix because the commit lies within it (`lemma_sends_prefix`).
- *`startup`'s restore.* `become_leader`'s new-leader path now says what it leaves (`fresh_lead`). The leader's
  voters match nothing, and its quorum set holds the universe (boundary row 30 at `new_leader`, as at
  `new_candidate`). The state keeps its vote, commits and ghost state. The accepted io stays the leader's, and the
  log ids are kept or grown by the blank entry (`blank_ext`). `update_internal_server_state` passes this on when
  there was no leader. `startup` (requires `inv_resume`, or `inv` when it does not resume; K7 on) then calls
  `ghost_resume`. That records the blank entry as `LClientRequest` when one was appended (nothing otherwise) and
  then the eager sends. The invariant follows from `lemma_append_coupled` (blank) or `lemma_resume_inv` (no blank),
  with the Engine of the resume plus the new leader as the starting point. The other branch, follower or learner,
  only sets `server_state`, which is no part of the invariant (`lemma_inv_server_state`).

So a resumed leader is coupled from `startup` on, under the finding rows 1 and 2 at `ghost_restart` (F-O2) and K
row 42.

### 2.11 Reads (O4-7)

Written 2026-10-08, after reading the carrier's read path (`handle_get_linearizer`, `process_pending_reads`), the
pending-read queue (`core/linearizable_read/pending_read_queue.rs`), the leader's clock (`proposer/leader.rs`
`update_clock`, `clock_progress`) and the host's acknowledgements (`core/heartbeat/worker.rs`,
`replication/mod.rs`, `replication/inflight_append_queue.rs`).

**What the code does.** A linearizable read at the leader takes the read log id `max(noop, committed)` (S7's
`read_index_ok`) and either answers at once (a single voter) or queues a pending read keyed by
`min_quorum_acked_at = now` (ReadIndex: `max_quorum_ack_age == 0`; a lease read, a positive age, is outside the gate,
K row 48). The leader's clock records, per node, the sending time of the newest RPC the node acknowledged
(`HeartbeatProgress`: the heartbeat worker on a reply that is not a higher vote, the streams on an acknowledged
append, `drain_acked`/`drain_conflicted`); its own entry moves with each acknowledgement. `process_pending_reads`
answers every queued read whose key lies strictly below the quorum's clock value (`drain_satisfied`), in key
order; expired reads fail (`drain_expired`).

**The spec's reads (S7).** `LReadRequest` queues a read with a fresh context and the leader's own acknowledgement;
probes are AppendEntries carrying the context (`read_ctx`); a follower echoes the context in its reply
(`LFollowerHeartbeat`, `LFollowerAppendEntries`, `LRejectAppendEntries`'s `reply_ctx`); `LReadRecvAck` counts an
echo for the probed read and every earlier one (`lo`); `LReadAnswer` answers the reads up to one whose
acknowledgers are a quorum.

**The coupling.**
- *Contexts.* Each queued read gets a fresh ghost context; the ghost state keeps, beside `reads_g`, each pending
  read's key (its instant). With a monotone clock (K row 48) key order is queue order.
- *Probes.* An RPC sent at instant `T` reads as the probe of `ctx(T)`, the newest pending read keyed below `T` (or
  carries no context). The eager sends (§2.7) record every component with each pending read's context too
  (`sends_ok`'s AppendEntries clauses quantify over the context: 0 or a pending read's, `probe_ctx`), so whatever a
  stream or the heartbeat worker sends after a read was queued is a recorded probe of it. A new read is followed by
  the eager sends again; a step that adds no context keeps them (`same_msgs`).
- *Echoes.* openraft's requests carry no read context on the wire, and a context cannot be a function of the
  request's content (two identical heartbeats sent before and after a read was queued probe different reads). The
  carrier's `handle_append_entries_request` therefore takes the context as a ghost argument from the host (K row 36
  gains it: 0, or the context of a read pending at the sender at the request's vote when it sent the request). After
  the request, a follower standing at the request's vote answers the request's heartbeat component (prev 0, no
  entry, commit 0, the context): `LFollowerHeartbeat`, whose reply echoes the context. This holds for a success and a
  conflict alike, as openraft's heartbeat worker credits the read clock on any reply at the leader's vote; a
  follower at a higher vote echoes nothing (its reply is a refusal, the leader's `HigherVote`).
- *Acknowledgements.* `HeartbeatProgress(target, T)` is `LReadRecvAck(term, ctx(T), target, 0)`, where `ctx(T)` is
  the context of the last pending read keyed before `T` (`last_below`); it is recorded when the notification moves
  the leader's clock (an invalid stream moves nothing). K row 49: the target answered, at this leader's term, the
  RPC this leader sent at `T`. **F-O3 breaks K row 49**: with a
  pipelined stream, `drain_acked` credits the reply to an earlier request with the sending time of a later
  entry-less request whose range ends at the same id (`findings.md`). The coupling states the row; the verifier
  cannot see past it, since the attribution is host code (K5's replication task).
- *The clock clause.* The invariant (`clock_ok`) reads the clock entry by entry (since O8-3d part 3; before, through
  `VecProgress::at_least`, the voters only): a node whose clock entry lies past a pending read's key acknowledged
  that read, learners included, since a membership change may promote a learner and `rebuild_progresses` keeps its
  clock. `increase_to` states that every entry after it is one before, or the increased id's at the new value;
  `Leader::update_clock` and `try_update_leader_clock` pass it on (this leader's and the target's entries, at `T`). A
  new leader's clock entries are empty but its own (`Leader::new`; the fresh entries are `IdVal::new(id, None)`, T3),
  so pending reads a resumed leader keeps (S8 keeps them) satisfy the clause through the leader's own
  acknowledgement. A new read's key is past no clock entry (K row 48). Each pending read carries the leader's own
  acknowledgement and a key (`ctx_ok`, `rkeys_g`: context to key), and contexts ascend in queue order, so a context
  names one position. An answer's quorum (`lemma_clock_quorum`) still reads `at_least`: a voter it counts has an
  entry past the key.
- *Answers.* `drain_satisfied(q)` answers the queued reads keyed below `q`, the clock's quorum value (K row 50: the
  host's queue answers exactly those). The coupling records `LReadAnswer` at the last pending read keyed below `q`
  (`last_below`), which answers it and every earlier one: keys do not descend in queue order (K row 48 at each push),
  so these are the reads keyed below `q`. Its quorum (`lemma_clock_quorum`): the clock vector is sound (O4-Q's
  invariant, now in `Leader::wf` for the clock too), so the voters whose clock is at least `q` are a quorum of the
  leader's membership; the clock counts the progress vector's voters (`static_ok`), one of whose configurations is
  the universe; each of those voters acknowledged the read (`clock_ok`). The reads are local (no origin), so nothing
  is sent. A single voter answers at once (B row 51: the universe is this node). Expired reads (`drain_expired`) and
  a lost leadership (`drain_all_with_error`, `fail_pending_reads`) touch only the carrier's queue: stutters; their
  ghost reads stay pending, as the spec allows.

**The read index.** S7's `read_index_ok` asks for a position at or above the commit holding an entry of the
leader's term. The read log id is `max(noop, committed)`, so the invariant tracks the leader's blank entry
(`noop_e`): an id of the vote's leader, in the shadow log at the current term, or (between the election and the
blank's append, inside one step) at the next index; outside a step it is in the log (`noop_in`, a conjunct of `inv`).
A committed id above the blank entry is then the leader's own (its leader is at most the current term's, being in
the log, and at least the blank entry's), which proves the boundary row `handle_get_linearizer` carried since O3;
and the read log id's index is at least the commit (a commit above the blank entry's index would be an entry of the
current term past it, so of the same leader, so above it in log-id order).

**Steps.** R1: the blank entry, the request (`LReadRequest` at the queue push and on the single-voter path), the
counter for contexts, K row 48 on the lease path. R2: the probes in the eager sends (each pending read's context) and
the follower's echo (K row 36's context). R3: the acknowledgements (K row 49) and the clock clause. R4: the answers
(the single voter's at once, `drain_satisfied`'s), the clock's quorum soundness, the expiry (a stutter).

### 2.12 The replication stream (O4-8)

Written 2026-10-08, after O5, to bring F-O1 inside the proof. Until now the stream task was host code under K5
(§2.7): every request it sends was recorded by the leader's eager sends. F-O1 is a window where K5 fails, found by
reading the host; the verifier could not see it because the code was outside the region.

**What the code does.** `StreamState::next_request` (`replication/stream_state.rs:66-121`) takes four reads, each at
an `await` or a channel borrow, so the core and other tasks may run between any two of them: (1) `get_log_id_range`
waits until the published submitted id (`io_submitted_rx`) passes the payload's `prev`; (2) `read_log_entries`
reads the entries from storage; (3) it reads the published accepted io (`io_accepted_rx`) and quits if its leader is
not the stream's (`leader_changed`); (4) it builds the request with the stream's vote, the read range, and
`leader_commit` read from `committed_rx`.

**The lift.** `next_request` moves into a port-own carrier, `StreamProtocol`, by the seed's lift mechanism (the body
verbatim, as `core/protocol.rs`; Verus verifies `async fn` bodies, and an awaited call's postcondition holds after
it). `get_log_id_range`, `read_log_entries` and `backoff_if_enabled` stay host code; the channel reads are host
glue. Their contracts are host rows.

**The commit.** A ghost predicate `published(v, c)`: the core sent `c` on the committed channel while this node led
at vote `v`. The Engine pushes `ReplicateCommitted { committed: c }` only in `try_commit_quorum_accepted`, at the
leader's vote, with `c` its cluster commit, at a step after which the share of `c` is recorded in the ghost log
(`sends_ok`, `LShareCommit`; proved, the postcondition of `try_commit_quorum_accepted`): so `published(v, c)`
gives a recorded commit of the leader of `v`. Host rows: the core
sends a pushed `ReplicateCommitted` on the channel, and a receiver reads only values sent on it (a watch channel).
So a read gives `published(v', c)` for some `v'`, nothing about which.

**The obligation.** `next_request` ensures that a request it returns carries a commit the leader of its own vote
published (`c` is `None` or `published(leader_vote, c)`).

**[O10-14, 2026-10-28] The entries half, proved: IOMatch at the stream.** `next_request` also ensures that every
spec message the follower may read the request as -- the component of each entry in the view (`ent_comp`, the
follower's `batch_map`), the first component (a refusal's, `first_comp`), the entry-less one (`empty_comp`) -- is a
`Send` to the target in the leader's ghost log at some state of the stream's vote (`coupling/stream.rs`:
`stream_snapshot`, `stream_sent`, `lemma_stream_sent`). The proof is the leader's eager record read backwards:
`sends_ok` holds at every step boundary while leading, so at a state whose shadow log holds the request's `prev` and
entries, the component at each position is on the menu, field by field (the term and the leader from the vote, the
prev's term from `id_here`, the entry's view from the shadow log; `lemma_comp_sent`). What stays trusted is where the
values come from, not that they were recorded: **K row 57** (when the stream has passed its leader check, some step
boundary of this node at the stream's vote, leading, holds the range's `prev` and the entries the store returned, and
the target is another member: the reads happened while the vote stayed `v`, a leader's log only grows at one vote,
and the store returns what the core appended) and K row 53, now stated in full (the store returns the range's
entries consecutively from right after `prev`). A log only grows within an incarnation, so "recorded at some state"
is "recorded" from then on. The commit half is as before (K row 52, finding row 3 = F-O1).

**Where the proof stops.** From the read, the stream knows `published(v', c)` for some `v'`; the leader check was on
another channel, read earlier. Nothing ties `v'` to the stream's vote: the obligation fails at the commit read. That
is F-O1: the node stepped down, led again at a later vote and published there, and the stream carried that commit
under its old vote. A finding row (3) states the missing fact, as finding rows 1 and 2 do for F-O2; the stream
verifies under it, and F-O1 is a run that violates it.

**[fix, F-O1, branch `openraft-fix`, 2026-10-31] The commit half, proved.** With the commit read before the leader
check (`read_commit_then_accepted`, K row 60), the check ties the commit to the stream's vote and the obligation is
an `assert`; finding row 3 is gone. With the reads in upstream's order the verifier rejects the same assertion
(`fixes.md` §3).


### 2.13 Membership changes (O8, draft of 2026-10-09)

Draft at O8-0; the spec side is `../spec/openraft-spec.md` S9.

**Views.**
- A membership entry's spec entry is `SetConfig { incoming, outgoing }` with `eager = true`, read off
  `Membership.configs` (`[A]` ↦ `{A, ∅}`, `[old, new]` ↦ `{new, old}`, ranks over the universe as for votes).
- The node's active configuration is `MembershipState.effective` (its log id is `conf_index`).
- `committed` is the last configuration entry at or below the commit (a coupling clause, `conf_ok`).
- The fold invariant (S9 part 2) is a clause of `inv_g`.

**Steps.**

| Code | Spec steps |
|---|---|
| leader appends a membership entry (`ReplicationHandler::append_membership`, from `LeaderHandler::leader_append_entries`) | `LProposeConfChange(SetConfig)` at the entry's position in the batch (eager: the configuration switches in the step, the parent becomes the known-committed entry, §4f); the guard's clauses are rows 55 and 56 at the handler and finding row 4 at the carrier (as built, part 3) |
| `rebuild_progresses` | no spec step; the progress and clock vectors are rebuilt on the effective membership (`upgrade_quorum_set`: an id that stays keeps its matching and clock, a new one starts empty; V2 and the clock clause cover learners too) |
| follower append (`FollowingHandler::do_append_entries`, `MembershipState::append`) | the accept step, then `LActivateConf` for each membership entry appended (eager) |
| follower truncation (`truncate_logs`, `MembershipState::truncate`) | the accept or refusal step's truncation; the reversion is S9's truncation rule, matched by `truncate` reverting `effective` to `committed` |
| snapshot install (`install_membership_snapshot`, the #1808 fix) | `LInstallSnapshot` (ii) or (iii) |
| commit of a membership entry (`MembershipState::commit`) | no spec step (the commit's own step); `conf_ok` follows |
| restart (`startup` over the rebuilt state; `StorageHelper::get_membership` is host, K row) | `LRestart`'s refold |
| carrier `change_membership` / `append_membership` | admission: `ensure_committed` gives "the parent is the known-committed entry" (§4f); `ensure_leader_log_committed` gives the barrier on `append_membership`'s path (`lemma_barrier`); `change_membership` takes no barrier: **finding row 4 (F-O4)** |

**Retired.** `static_ok`'s universe configuration and boundary row 30 (static voters).

**Kept.**
- K1 is narrowed to the fixed universe.
- K13 is narrowed to non-eager entries (none in openraft).
- The new host contract (a K row) is restart's membership: `get_membership` returns the last two membership
  entries of the durable log, as `storage/helper.rs:351-377` does.

**Step plan, as revised at O8-3 (2026-10-09).** The spec side needed two more revisions before the port could be
coupled (`../spec/openraft-spec.md` S9 §4d and §4e): a `SetConfig` entry applies unchecked (legality is an
invariant of the logs), and the knowledge rule (S6', K13, S10's leader clause) binds the at-commit discipline only.
The port side then goes in three steps:
- **O8-3b, the views under the gate.** The final views and invariant, while the static gate's rows still keep every
  membership entry above index 0 out of the log (K row 36 for requests, boundary row 33 for client batches, and the
  snapshot and restart rows below).
- **O8-3c, the generic proofs.** Votes, commits and reads count a quorum of the effective membership (`qs_ok`), and
  no proof reads `gate_log`'s no-change clause.
- **O8-3d, the sites.** One at a time, each gate row is lifted and its site recorded with configuration entries:
  the follower's accept and truncation, the leader's append (the proposal, with F-O4's finding row), the snapshot
  install, and the restart.

**As built at O8-3b.**
- *Views* (`coupling/member.rs`). `mem_view` maps a membership to the spec's pair: `[A]` to `(A, ∅)` and
  `[old, new]` to `(new, old)`, over ranks. `pay_change` maps a membership payload to its `SetConfig` and any other
  payload to `NoChange`; `ent_view` and the request components use it. α's configuration is
  `RaftState::active_conf`: the effective membership's view above index 0, else the initial configuration.
  `conf_index` is the effective membership's index.
- *Invariant.* `mem_ok`, a conjunct of `inv_g1` and of `inv_resume`, ties the membership state to the shadow log:
  - the effective membership is the last configuration entry, at its index;
  - the committed membership is the one before it, or the same;
  - each is well formed (one or two configurations, within the universe);
  - at index 0, each is the initial configuration.
- *Frames.* The seed pass that adds the ghost frame (`gs_frames`) now also adds `mem_frame` (the effective
  membership stays; the committed one stays or becomes the effective one) to every function that can change a
  `RaftState`, except the ten that may install a membership (`EFF_SKIP`). Those state their effect instead, in the
  new table `scripts/port_openraft_o8.py`:
  - `MembershipState::{append, truncate, commit, install_membership_snapshot}`;
  - `last_two_memberships` (the last two membership entries, `back_mems`) and `append_membership`, whose `for`
    loop is proved over the iterator's history;
  - `do_append_entries`; `truncate_logs` and `ensure_log_consecutive` (`mem_revert`);
  - the follower's `append_entries` (a revert at most, when no entry carries a membership);
  - `membership_install_snapshot` and `install_full_snapshot` (`mem_snap`).

  The payload's and the entry's membership are in specifications (`has_membership_spec`, `membership_spec`), with
  `get_membership`, `with_membership`, `membership` and `Entry::new` specified. `Membership::clone` keeps the
  configurations. `StoredMembership`'s derived `Clone` is written out with its specification (T16).
- *Host rows.* `initialize`'s membership is the initial configuration (K2). `ghost_init` starts with no membership.
  A restart's rebuilt membership satisfies `mem_ok` against the durable shadow log (K row 54, `get_membership`).
  Under the gate, a snapshot's membership is the initialization entry's or none (`snap_req_ok`).

**As built at O8-3c, part 1: the quorum sets (2026-10-09).** `static_ok` is now `qs_inv`: a candidate's and a
leader's quorum set is (a copy of) the effective membership, which has a log id (`qs_ok`). The election tally,
the commit quorum and the read clock count a quorum of the membership: in ranks, a quorum of its view, the active
configuration (`lemma_mem_quorum_any`, joint configurations included). Boundary row 30 (static voters) is retired:
`new_candidate` and `RaftState::new_leader` state that they copy the effective membership, and the campaigner's
membership row (B row 24, K row 42 at a restart) gives it a log id. `mem_ok` gains that a membership without a log
id is the default one (no configuration, no node), and `Membership::clone` keeps the nodes too.

**As built at O8-3c, part 2: no generic proof reads the gate (2026-10-09).** The streams' sends and the
leader's learned commit no longer ask for a log without configuration entries (`plain_log` is gone): the eager
discipline drops S6''s and S10's configuration clauses. The campaign guard no longer asks for a voter of the
active configuration (the spec's guard binds the at-commit discipline only, matching openraft's
`is_voter_in_effective_or_committed`), and "no configuration entry above the active one" comes from `mem_ok`. The
gate's no-change clause is still read at the four sites O8-3d lifts: the follower's accept, the leader's batch,
the snapshot install and the restart.

**As built at O8-3d, parts 1 and 2: the follower's accept, the snapshot, the restart; the gate's no-change clause
dropped (2026-10-10).**
- *The follower's accept.* K row 36's "no membership entry" is replaced by "a membership entry is well formed,
  the initialization entry's is the initial configuration". `FollowingHandler::append_entries` states its effect
  precisely (`acc_mem_rel`): the cut at the first conflict (`mem_cut_if`, when the log holds that index), then the
  batch's last two membership entries (`mem_appended`, `back_mems`), and B row 25 (the conflict lies above the
  committed membership entry). `ghost_ae_accept` proves `mem_ok` and the spec's configuration through
  `lemma_acc_mem` (`lemma_acc_mem_cut`: the cut's configuration is `conf_after_cut`, by `lemma_cut_mem`;
  `lemma_acc_mem_app`: the appended entries, by `lemma_append_mem`), and the components' configuration
  (`comps_conf`) is the spec log's (`lemma_comps_conf_log`, `log_conf`). `lemma_comps_step` proves S9's
  `ae_conf_after` per component: the cut's configuration at the conflict, then each placed configuration entry's.
  The refusal (`ghost_ae_conflict`) is split: `conflict_req` and `lemma_conflict_post` (the resource limit).
- *The snapshot.* K row 47's "no membership entry" is replaced by `snap_mem_ok`: the snapshot's membership is the
  content's last configuration entry (its index, its change), or the initialization entry's. `mem_snap` is now the
  code's own relation (`install_membership_snapshot`): an effective entry the snapshot covers is replaced by the
  snapshot's, with the committed one; one beyond it is kept; the committed one is replaced only by a greater log
  id. `install_full_snapshot` ensures `snap_mem_rel` (a conflict's cut above the commit first). B row 47 gains log
  matching below a held id, "a committed membership entry beyond the snapshot is not below the snapshot's
  membership id", and "a conflicting snapshot lies above the committed membership entry". `lemma_snap_mem` covers
  the three cases (`lemma_mem_snap_held`, `lemma_mem_snap_content`); the not-held install writes the content's
  configuration (`snap_sets` gains `Config`, `Outgoing`, `ConfIndex`; the spec's third outcome). `lemma_snap_post`
  is split (`lemma_snap_logs`).
- *The restart.* The restart writes the configuration: a follower's is the durable log's last configuration entry
  (`log_conf`, `restart_conf_index` under the eager discipline); a resuming leader's is `conf_after_cut` at the
  durable length, which `lemma_conf_after_cut_log` shows is the same. K row 54 (`mem_ok` against the durable
  prefix) gives it through `lemma_conf_of_log_g`. `lemma_plain_prefix_config` is gone.
- *The gate.* `gate_log` no longer says that the log has no configuration entry; `lemma_gate_conf`,
  `lemma_mem_ok_gate` and `lemma_mem_snap_gate` are removed. `mem_wf` gains that each configuration is non-empty
  (`ensure_quorum_defined`), which B row 51 (a single voter) needs: `lemma_mem_view_single`.
- *Lifted at part 3.* Boundary row 33 (a client batch holds no membership entry): below.

**As built at O8-3d, the known-committed entry (S9 §4f, 2026-10-10).** The user chose a spec state component for
openraft's committed membership over a narrower port row (§7). α gains `conf_committed: state.com_index()`.
- *Frames.* The seed pass's membership frame is now exact (`membership_state == old(..)`) for every function but
  the commit chain (`MEM_COMMIT`: `update_local_committed`, `update_committed`, `try_commit_quorum_accepted`,
  `update_matching`, `update_progress`, `update_local_progress`), which keeps `mem_frame` and adds `mem_commit_ok`:
  a committed membership that became the effective one did so with the new local commit at or above the effective
  entry's index. `MembershipState::commit` states that (from its B row, by index), through the glue
  `lemma_opt_index_ge`. The coupling's own frames (`ghost_ae_vote`, `lemma_append_coupled`, `lemma_campaign_coupled`,
  the vote ghost ops, `lemma_inv_frame_misc`, `lemma_resume_inv`, `fresh_lead`) ask for the exact one; `learn_req`
  and `lemma_after_commit` take `mem_commit_ok`.
- *Recordings.* Every record that the spec lets move the entry writes `ConfCommitted`: the follower's components
  (`fae_sets`, by `ae_conf_committed_after`; `comps_cc` across a batch, `lemma_comps_cc_log`: unchanged until a
  configuration entry is placed, then the second-to-last configuration entry of the new log), the refusal's cut
  (`conf_committed_after_cut`, kept: the committed entry lies below the prev), the install (`snap_sets` takes the
  post state's committed index; held: kept or the content's last configuration entry, by `mem_snap`), the restart
  (`second_last_conf_index` of the durable log), and the two commit steps (`ghost_learn_commit`,
  `ghost_advance_commit`, with `conf_committed_step_ok` from `mem_commit_ok`).
- *Port side of the accept.* `lemma_acc_conf_committed` = `lemma_acc_cc_spec` (the spec's value) +
  `lemma_acc_cc_port` (`lemma_acc_cc_facts`, `lemma_acc_cc_placed_iff`, `lemma_appended_cc`): `mem_appended`'s last
  two membership entries give the second-to-last configuration entry of the new log (`lemma_mem_ok_second_last`:
  under `mem_ok`, a committed index below the effective one is that entry), or the committed membership stays.
- *K row 54* gains "the committed one is the earlier of the last two" (`com_index < eff_index || eff_index == 0`),
  which makes the restart's value `second_last_conf_index` of the durable log.
- *Composite.* `raft_composite.rs` keeps the entry in its handlers and takes the follower's rule in the append.

**As built at O8-3d, part 3: the leader's batch (2026-10-10).** Boundary row 33 is lifted: a client batch may hold
one membership payload (B row 17 keeps it to one). Whole crate 4296 verified (pinned), 0 trigger notes.
- *The recording.* `batch_entries` reads a membership payload as the configuration entry `LProposeConfChange`
  appends (value 0, the whole configuration as the change, `mem_change`) and any other payload as before.
  `RaftState::record_batch` (was `record_client_requests`) records one closed segment per entry: `LClientRequest`,
  or at the membership entry `LProposeConfChange` with six writes (log, accepted, configuration, outgoing,
  `ConfIndex`, `ConfCommitted`). `cr_post` is the fold of `cr_step`, `cr_closed` its closed form
  (`lemma_cr_closed`). `batch_ok` states what the recording needs of the batch at its start (`lemma_batch`): the
  leader's term, at most one configuration entry (`one_change`), and for it S9's guards (`change_guards`), which
  carry over the client requests before it (`lemma_guards_carry`). `Engine::lemma_batch_ok` proves them from the
  port: the change names servers (K1, from `mem_wf`), it is legal (a non-empty incoming configuration whose quorums
  meet the active one's, row 56), every configuration entry is applied (`mem_ok`: nothing above the effective
  entry), the parent is the known-committed entry (`ensure_committed`, §4f), and F-O4's clause (`refines_or_barrier`).
- *The handler.* `leader_append_entries` ensures what it did with the batch's membership payload (`batch_mem`): the
  previous effective membership becomes the committed one, the entry is effective at its index (`first + j`, with
  `first` past the leader's last log id), the progress and the clock are rebuilt on it (`rebuild_progresses` →
  `upgrade_quorum_set` → `new_from`: an id that stays keeps its entry, `kept_or_fresh`, `kept_matching`; a new voter
  matches nothing; a new clock is at the bottom; the accepted value is the bottom or a voter's progress), and rows
  55 and 56 hold on the effective membership. Its `for` loop over the payloads is proved over the iterator's history
  (the ids cover the batch; one membership payload per batch, B row 17, as a loop invariant). It requires the parent
  known committed and F-O4's clause, both the caller's.
- *The coupling.* `lemma_append_coupled` takes the batch's membership position (`jm`): `lemma_mem_append` gives
  `mem_ok` (the new effective entry at its index, the committed one the old effective, nothing in between), α's
  configuration fields are the closed form's, `qs_inv` reads the rebuilt quorum sets (copies of the membership), V2
  reads the kept entries (`kept_matching`) and the rebuilt accepted value (a voter's matching), the clock clause the
  kept clock entries. Without a membership payload the lemma is as before (the frames exact).
- *Learners.* A membership change may promote a learner, whose matching and clock entry the rebuild keeps. V2
  (`leader_ok`) and the clock clause (`clock_ok`) therefore cover every entry of the progress vectors, not the
  voters only: `update_at` states that it keeps every entry (the learners in place), `increase_to` its per-entry
  effect, `VecProgress::new` that every entry is fresh, and `Leader::new`, `new_leader`, `into_leader`,
  `establish_leader`, `fresh_lead`, `lemma_fresh_kept`, `lemma_after_ack`, `update_clock` and
  `try_update_leader_clock` are restated per entry (`update_matching` recorded every node's acknowledgement
  already). K row 48 reads "no clock entry" (`Engine::k48`). `lemma_clock_none` is gone.
- *The carrier.* `write_entries` requires, for a membership payload, that the effective membership is the
  committed one (`ensure_committed`, through `next_membership` and `validate_append_membership`) and F-O4's
  clause (`refines_or_barrier`). On `append_membership`'s path `ensure_leader_log_committed` ensures that the
  cluster commit is at or above the leader's blank entry, and `Engine::lemma_barrier` turns that into "an entry of
  the leader's term is committed" (the cluster commit's leader is at least the blank entry's and at most the
  committed vote's, which is at most this vote: `cc_lid_le`, `cc_le`, so the committed vote is this vote and the
  cluster commit is at most the local commit, `lead_cc_e`). On `change_membership`'s path nothing gives it:
  **finding row 4** (F-O4, `findings.md`). `cluster_committed`'s `and_then` is written out as a match (T3).
- *Rows.* B row 55: the proposed membership is well formed (its nodes in the universe, K1; each configuration
  non-empty, `ensure_quorum_defined`). B row 56: its quorums meet the active configuration's (openraft's
  `next_coherent`/`bridge_to` on `change_membership`'s path, `validate_append_membership` on the other; not stated as
  a postcondition). Both at `leader_append_entries`, on the payload's membership.

**As built at O8-4: composition and fidelity (2026-10-10).**
- *The initial configuration.* With membership changes, the universe (K1: every node the cluster will ever name) is
  no longer the initial membership: a node joins as a learner and may be promoted. `Engine::ghost_init` takes the
  initial configuration as a ghost argument (`cfg0`, the ranks of `initialize`'s voters, K2), `universe_ok` asks
  only that it is a non-empty subset of the index space (it was the whole space), and the composition bridge
  (`compose_bridge.rs`) certifies each Engine with its own constants' initial configuration: `cluster_ok` requires
  the Engines to share it, and `theorem_openraft_safety` takes it as a parameter (`cfg0_ok` from `universe_ok`).
  B row 51's proof reads the non-emptiness instead of "every node is a voter".
- *The differential harness* (`port-audit.md` §12) gains the membership paths at the `RaftCore` boundary:
  `change_membership` (one step of `Raft::change_membership`: `AddVoterIds`, `RemoveVoters`, `ReplaceAllVoters`,
  `AddNodes` as `add_learner`, `RemoveNodes`, with and without `retain`) and `append_membership` (a caller-built
  uniform membership), under a completion-only progress responder whose result the trace prints; scenarios 14–17
  (membership changes alone, with crashes/partitions/drops/pre-vote, with snapshots, with both), where the last
  node starts outside the membership. The host side gains `RaftCore`'s responder paths, which the writes with no
  responder never exercised: the responders of an apply batch learn their commit and are completed by the state
  machine (`ClientWriteResponse`, the entry's membership), and a purge or truncation completes the responders of
  the discarded entries with `LogEntryDiscarded`. The state line prints the membership state. 288/288 runs
  byte-identical (8 seeds, 10,000 steps), 6,825 membership requests of which 690 applied (`port-audit.md` §12).
- *The unit tests.* openraft's tests of the membership handlers (`append_membership_test`,
  `update_committed_membership_test`) run against the port with the rest: 402 pass, the 7 by-design differences
  unchanged (`scripts/openraft_tests/expected.txt`).

### 2.14 The heartbeat workers (O10-15, 2026-10-28)

**What the code does.** For `Command::BroadcastHeartbeat` the core runs `RaftCore::broadcast_heartbeat`: if the node
still leads in the command's session (vote and membership), it builds, for every progress entry but its own, a
`HeartbeatEvent { time, matching, cluster_committed }` (the entry's matching, the cluster commit's log id) and puts it on
that follower's worker channel. A worker sends `AppendEntries { vote: its leader's vote, prev_log_id: matching,
entries: [], leader_commit: cluster_committed }` for the last event it read. Workers are rebuilt with every new
leadership and closed when the leader steps down.

**IOMatch, as the paper's queue case.** `broadcast_heartbeat` is lifted into the carrier (body verbatim but for the
iterator chain written as a loop, T3) and the events it hands the host are the queue: `HeartbeatWorkersHandle::
broadcast` requires `hb_events_sent` (`coupling/heartbeat.rs`), i.e. for every event to a node of the universe, the
entry-less component at the matching is a `Send` to the target in the leader's ghost log, and the share of every
position up to the commit is a `Send` (`LShareCommit`'s broadcast). Proof (`lemma_hb_sent`): the leader's eager record
`sends_ok` at the state the events were built from; the matching's term comes from a new clause of the leader's
invariant (`leader_ok`: a follower's matching is in the shadow log at its term), kept from K row 34 stated in full;
the commit is within the local commit at the leader's own vote (`lead_cc_e`, `lemma_hb_commit_own`), and otherwise by
**boundary row 59** (a leader's cluster commit from an earlier vote lies within its local commit: it holds every
committed entry by Raft's election restriction, a cluster-level fact a single node's invariant cannot see). The host
part is **K row 58**: a worker sends, for the event it read, the request above under its leader's vote, and reads only
its own leadership's events. With §2.12 this retires K5: what a stream or a heartbeat worker sends is proved up to
K rows 53/57/58, boundary row 59 and finding row 3 (F-O1, the stream's commit).

### 2.15 StateMatch in the one format: inventory and plan (phase 0, 2026-11-20)

The format is `theory/contract-framework.md` §8.4. Today `coupled` is already `replay(glog) == alpha()` (`view.rs`),
but `view_with_role` reads eleven of `LState`'s eighteen fields from the mirrors of `GhostState` (`gstate.rs`), and the
clauses that tie the mirrors to the code are conjuncts of `inv_g1`. The table in §2 above is out of date: it reads
`accepted`, `durable_len` and the configuration fields from the code, and the configuration as static. Phase 3
replaces it with the generated table.

Measured at `main` `208409e2`.

| Field | `view` today | Target | Clauses that tie it to the code today | When | Relation |
|---|---|---|---|---|---|
| `current_term` | code: `term_view` (the vote's leader id through `enc` over the universe) | code | — | — | — |
| `role` | code: `leader` / `candidate` | code | — | — | — |
| `has_voted` | `voted_g` | replay | none of its own: the condition of `grant_ok` | — | — |
| `voted_for` | `voted_for_g` | replay | `grant_ok` (it names the vote's node) | `has_voted` | eq |
| `log` | `log_g` | replay | `log_ids_agree` (length; the term of every held position); `log_mono`'s second clause (terms at most the code's term); `mem_ok` (the membership state against the log's configuration entries); `acc_ok`'s term clause (the term at the accepted index); `noop_e` (the blank entry's term); `leader_ok`'s `held_prev` (a follower's matching is in the log at its term); between steps, `noop_in` | always; `acc_ok` off a leader; `noop_e`, `held_prev`, `noop_in` at a leader | eq (length); window-eq (held terms); le (terms); eq at one position |
| `commit_index` | code | code | — | — | — |
| `votes_granted` | `votes_g` | replay | `tally_ok` (own vote, and every voter the candidate's progress marks granted) | Candidate | subset |
| `match_index` | `match_g` | replay | `leader_ok` (another node's matching is at most its `match_index`) | Leader | le |
| `next_index` | `next_g` | replay | none | — | `true` (no clause today) |
| `pending_reads` | `reads_g` | replay | `clock_ok` (a node whose clock passed a read's key acknowledged it) | Leader | subset |
| `served_ctxs` | `served_g` | replay | none (only `ctx_ok`: below the AUX counter `next_ctx_g`, a shape clause) | — | `true` |
| `config`, `outgoing` | code: the effective membership through the universe; the initial configuration (K) when none is effective | code | — | — | — |
| `conf_index`, `conf_committed` | code: `eff_index`, `com_index` | code | — | — | — |
| `accepted` | `accepted_g` | replay | `acc_ok_e`: at a leader, the log's length; elsewhere `acc_ok`, the accepted io's index | by role | eq |
| `durable_len` | `durable_g` | replay | `leader_ok` (the leader's own matching is at most `durable_len`) | Leader | le |
| `sent_len` | `sent_g` | replay | none | — | `true` (no clause today) |

**Shape clauses, not ties** (rule 4: no executable field):
- `gate_log`'s `0 <= durable_len <= |log|` and `log[p].term >= 1`;
- `log_mono`'s first clause (terms do not decrease);
- `ctx_ok` (contexts below the AUX counter `next_ctx_g`, ascending, keyed by `rkeys_g`, acknowledged by the node
  itself).

Each is judged once the mirrors are gone: a predicate of its own, or a lemma of the replay's invariant.

**Clauses that mix fields, split by field.**
- `leader_ok`: `match_index` (another node), `durable_len` (the node itself) and `log` (`held_prev`). Its `lid_in`
  clauses read only the code and stay a code invariant.
- `acc_ok_e`: `accepted`. Its leader branch's `lead_io_ok` reads only the code and stays out.
- `acc_ok`'s term clause is about `log`. It cannot be split from the `match` over the accepted io: it stays under
  `accepted`, and `tie_log` names it.

**The mirrors' footprint.** 483 references in 17 files:

| Mirror | References | Writes |
|---|---:|---:|
| `log_g` | 213 | 17 |
| `voted_g`, `voted_for_g` | 15, 15 | 4, 4 |
| `votes_g` | 22 | 6 |
| `match_g` | 23 | 6 |
| `next_g` | 13 | 6 |
| `durable_g` | 34 | 17 |
| `sent_g` | 28 | 7 |
| `accepted_g` | 35 | 11 |
| `reads_g` | 59 | 7 |
| `served_g` | 26 | 7 |

The writes are counted as field initializers. 29 spec functions read the mirrors directly; 70 proof and 27 exec
functions name them in contracts, frames and asserts. The spec functions:
- the view: `view_with_role`;
- construction: `fresh`, `gs_of_view`;
- the ties of the table;
- the shape clauses;
- the entry-point premises `snap_agree_ok` (`engine_impl.rs`), `k48` and `ack_recv` (`core/protocol.rs`), and
  `restart_ok`;
- proof helpers: `id_here`, `acc_b1`, `acc_cut`, `acc_state`, `acc_cc_facts`, `lid_here` (`follow.rs`),
  `committed_at_current_term` (`member.rs`), `held_prev`, `held_entry` (`stream.rs`).

`next_ctx_g` and `rkeys_g` are AUX (§8.3: a fresh-name counter and the instants of the reads' keys), not view fields,
and stay.

**Why the mechanical removal failed** (branch `ghost-mirrors-or-wip`, 2026-11-09: 1,134 of 1,142). Six places build
a state the log does not describe by setting mirrors and keeping the ticket log, then apply the predicates to it:
- `restart_ok`'s durable view `dv` (`restart.rs`, three sites: the log cut to `n`, `durable_len = n`);
- `gs_of_view` (a restart's ghost state read off the certificate's view);
- the follower's cut `acc_b1` (`follow.rs`);
- the snapshot install's `q` (`snap.rs`).

With the mirrors read from the replay, these states read the uncut log. The remaining failures were three rlimit
overruns (`ghost_read_request`, `ghost_read_answer`, `ghost_vote_req`).

**Plan** (the format's rule 5 first, then the mirrors):
- *1a, the interface; no mirror removed yet.* The predicates that are invariant clauses, premises, or applied to a
  state the log does not describe take the spec state `s: LState` as their last argument, and read `s.f` where they
  read `gs.f_g@`. There are sixteen:
  - on `RaftState`: `log_mono`, `ctx_ok`, `acc_ok`, `gate_log`, `grant_ok`, `log_ids_agree`, `mem_ok`;
  - on `Engine`: `noop_e`, `clock_ok`, `noop_in`, `acc_ok_e`, `leader_ok`, `tally_ok`, and the premises `k48` and
    `snap_agree_ok`;
  - the free `held_prev`.

  Every call passes the state's `gview()` (`gstate.rs`): the eleven mirrored fields from the mirrors, the rest from
  the replay, which these predicates do not read. So each predicate means what it meant, the six places above included,
  which pass their own state's `gview()` for now. Between converted predicates the argument is passed on. The proof
  helpers that read mirrors of real states only (`acc_cut`, `id_here`, `lid_here`, `held_entry`, ...) are left for
  1b, where they read the replay.

  **Done 2026-11-20.** 16 definitions and 162 calls. All OpenRaft modules: 1,300 verified, 0 errors, against
  1,299 before; the one more is `lemma_gview`. 8 min 22 s, against 8 min 15 s. Two things it took:
  - *`lemma_gview` (`gstate.rs`).* A broadcast lemma stating `gview()`'s eleven fields as the mirrors. Without it,
    a predicate's quantifier, now triggered on `s.pending_reads[j]` with `s` a state's `gview()`, did not fire on a
    proof's terms over the mirrors (three asserts in `read.rs`), and four functions ran out of rlimit
    (`ghost_read_ack`, `ghost_snap_stale`, `ghost_vote_req`, `lemma_or_kept`).
  - *Only where it is needed.* Broadcast in every module that names `gview()`, it pushed `follow.rs`'s and
    `commit.rs`'s largest functions over rlimit. It is broadcast in `read.rs`, `snap.rs`, `vote.rs` and
    `exec_bridge.rs` only. `gview` itself moved from `view.rs` to `gstate.rs`: a module cannot broadcast a lemma
    about a function it defines (Verus reports the module-level reveal as a cycle).
- *1b, the mirrors, one field or a small group at a time.* `view_with_role` and `gview` read `replay(glog).f`
  (marked `[replay]`); the field, its writes and its frame clauses go. The six places above then pass an explicit
  `LState` for the fields they cut, for example `LState { log: v.log.take(n), durable_len: n, ..st.gview() }`. Once
  the eleven are done, `gview()` is `replay(self.glog())`.

  Progress, each step with all OpenRaft modules verified:
  - `next_g` (2026-11-20). Gone: 3 ghost assignments, 7 struct-literal items, the declaration. 1,300 verified.
    `lemma_acc_mono_order` (`follow.rs`, already at `rlimit(20)`) went over: it hides `Engine::coupled`, which it
    does not use, rather than raise its limit.
  - `sent_g`, `served_g` (2026-11-21). 22 ghost assignments, 19 items. The frames that said the replay changed only
    in `sent_len`, to the mirror's value, now leave `sent_len` free: `LState { sent_len: replay(..).sent_len, ..old
    replay }`. `ghost_read_answer` reads the served set before the step from the replay it started from. 1,300
    verified, no other change.
  - `voted_g`, `voted_for_g`, `votes_g` (2026-11-21). 20 ghost assignments, 17 items. 1,300 verified, after three
    fixes:
    - *`restart_ok`, a premise, changes form.* It said that the restarted state's mirrors are the certificate's view
      `v` (`gs_of_view`) and that `grant_ok` and `ctx_ok` hold of the mirrors. It now says `st.grant_ok(v)` and
      `st.ctx_ok(v)`. When `restart_ok` is stated, the ghost log is not yet the certificate's (`ghost_restart` sets
      it), so the replay is not `v`. Same meaning: with the mirrors equal to `v`, the old clauses are these.
    - *`lemma_or_reach`* (`exec_bridge.rs`) hides `Engine::coupled`, which it does not use.
    - *`lemma_accept_comps`* (`follow.rs`) uses `coupled`. It first got `rlimit(15)`; the `match_g` step replaced
      that by hiding `replay` (below).
  - `match_g` (2026-11-21). 3 ghost assignments, 7 items, 9 reads moved to the replay (one through a snapshot of the
    ghost state, `g1` in `commit.rs`, by hand). 1,300 verified, after one fix. `ghost_learn_commit` (`fcommit.rs`,
    already at `rlimit(120)`) went over.
    - *The cause.* Every field read from the replay adds, for each state a proof names, a term
      `replay(X.glog())`. `replay` is recursive, and each new term is unfolded once into the core's fold.
    - *The remedy, local.* `hide(crate::protocol::ghost_log_core::replay)` in the function. Its body uses only what
      the step lemmas state of the replay, never the definition. With it, `ghost_learn_commit` passes at its
      `rlimit(120)`, and `lemma_accept_comps` at the default, so its `rlimit(15)` is gone.
  - `reads_g` (2026-11-21). 13 ghost assignments, 8 items, 31 reads moved to the replay (three in `core/protocol.rs`,
    which names the replay with its full path). 1,300 verified, no other change.
  - `accepted_g`, `durable_g` (2026-11-21). 16 ghost assignments, 30 items, 11 reads. 1,300 verified, after:
    - *`restart_ok`'s durable view.* It passes `dvs = LState { durable_len: n, ..dv.gview() }` to `log_ids_agree`,
      `gate_log` and `log_mono`. The durable prefix `n` was the mirror `durable_g` of `dv`.
    - *Two lemmas' frames by hand.* `post.gs.accepted_g == mid.state.gs.accepted_g` (`follow.rs`) is the replays'
      `accepted`; `g1.durable_g@` (`commit.rs`) is `e1`'s replay's.
    - *`lemma_or_kept`* (`exec_bridge.rs`) hides `Engine::coupled`. Hiding `replay` did not bring it under the limit.
  - `log_g` (2026-11-21), the last. 5 ghost assignments, 18 items, 218 reads. `gview()` is now `replay(self.glog())`,
    and `lemma_gview` is gone. The states the log does not describe pass their own spec state:
    - `restart_ok`: `dvs = LState { log: v.log.take(n), durable_len: n, ..dv.gview() }`. `gs_of_view` and the clause
      `st.gs == gs_of_view(st.gs, v)` are gone; with no mirror left, the clause said nothing.
    - The follower's cut: `acc_b1_s(mid, seg)`, the kept prefix with the rest of the replay (`follow.rs`).
      `lemma_appended_cc` takes it as `b1s`.
    - The snapshot install: `lemma_snap_mem` takes `qs`, the install's spec state.
    - Thirteen membership lemmas (`member.rs`) take the spec state of each state they read, appended last:
      `lemma_mem_keep_commit`, `lemma_mem_append`, `lemma_mem_keep`, `lemma_append_mem`, `lemma_conf_after_cut_log`,
      `lemma_mem_snap_content`, `lemma_mem_snap_held`, `lemma_cut_mem`, and, on `self`, `lemma_mem_ok_second_last`,
      `lemma_mem_ok_restart_committed`, `lemma_conf_of_log`, `lemma_member_eff_some`, `lemma_qs_conf`. Rule 5 for
      lemmas: the cut and the install apply them to a state the log does not describe.

    1,299 verified, 0 errors (one fewer: `lemma_gview`). Time: 17 min 41 s, against 8 min 15 s before 1a.
  - *The time, closed* (2026-11-21). Per-function timing (`--output-json --time-expanded`) put the increase in two
    functions that stayed under their limits: `Engine::append_entries` (51 s to 531 s, at `rlimit(80)`) and
    `ghost_become_leader` (22 s to 84 s). Both hide the core's `replay` now: 27 s and 8 s. All OpenRaft modules:
    1,299 verified; wall time 461 s against 620 s for the tree before 1a in the same timed run, CPU time 2,173 s
    against 2,902 s. The largest increase left is `lemma_orc_kept` (`exec_bridge.rs`), 2 s to 18 s. Order, from
  the smallest footprint and no tie: `next_g`, `sent_g`, `served_g`; then `voted_g` with `voted_for_g`, `votes_g`,
  `match_g`, `reads_g`, `accepted_g`, `durable_g`; `log_g` last.
- *2.* The ties of the table move from `inv_g1` into `replay_fields_inv` (`view.rs`), one `tie_<field>` each.
  `inv_g1` calls it; the shape clauses are decided one by one.

Where the solver slows down once the replay is unfolded (the three functions above), the replay's accessor is made
opaque and revealed locally. Each case is recorded here.

**Phase 2, done 2026-11-21** (`view.rs`). `inv_g1` reaches the ties only through `Engine::replay_fields_inv(s)`,
eleven `tie_<field>` in the view's order, each with its clauses, when and relation in its doc comment.
- *Split by field.*
  - `leader_ok` is `leader_ids_ok` (code), `leader_durable_ok`, `leader_match_ok` and `leader_held_ok`.
  - `log_mono` is `log_order` (shape) and `log_term_bound` (tie).
  - `gate_log` is `gate_shape` (shape) and `gate_ids` (code).

  The three old names stay as the conjunction of their parts, for the lemmas' contracts; the invariant does not
  go through them.
- *Not split.* `acc_ok_e` is whole under `tie_accepted`: its `acc_ok` matches on the accepted io, and the clause
  about the log's term sits inside the match. `tie_log` names it.
- *`true` ties.* `tie_has_voted`, `tie_next_index`, `tie_served_ctxs`, `tie_sent_len`, each with its reason.
- *Shape clauses.* `replay_shape_inv(s)`: `log_order`, `gate_shape`, `ctx_ok`. Kept as predicates, not turned into
  lemmas of the replay's invariant: that would need new proofs over the spec, outside a change of form.
- *The view.* Its seven code fields are marked `[code]`, the eleven others `[replay]`.

All OpenRaft modules: 1,299 verified, 0 errors. One fix: `follow.rs` hid `Engine::leader_ok`, which the invariant
no longer reaches there (Verus panics on hiding a definition the module does not use); it hides the four parts.

**Negative controls** (2026-11-21, at `1a1b51ab`; each mutant in `view.rs`, all OpenRaft modules verified, so the
modules that use the mutated definition are among them):

| Mutant | Result | Where it fails |
|---|---|---|
| A `[code]` field of the view reads the wrong value: `commit_index: state.commit_view() + 1` | 17 errors | `commit`, `fcommit`, `follow`, `heartbeat`, `leader`, `read`, `restart`, `snap`, `view`, `vote`, a handler |
| A tie's inequality reversed: `leader_match_ok` with `m.index >= s.match_index[..]` | 4 errors | `commit`, `leader` |
| A tie replaced by `true`: `tie_voted_for` | 3 errors | `fcommit`, `leader`, `vote` |

The unmutated tree: 1,299 verified, 0 errors.

**Open point, decided as the work reaches it.** `noop_in` holds between steps only (it is in `inv`, not `inv_g1`).
It stays there, and `tie_log` names it (§8.4, rule 6).

### 2.16 Audit of two replay fields: the reads and the durable prefix (2026-11-21)

The field table of §2 shows `pending_reads`, `served_ctxs` and `durable_len` with weak ties or none. This audit
follows each from the code to the spec, to see whether a step holds only because ghost state agrees with ghost state.
It read the code and the pinned upstream (`third_party/openraft`); it ran no new proof. No defect found; three
unstated host assumptions found, listed at the end.

**The reads.**
- *Where the code keeps them.* The carrier's `PendingReadQueue` (`core/linearizable_read`), keyed by the instant
  each read needs a quorum to pass. It is host code outside `verus!`. The spec's `pending_reads` and the AUX map
  `rkeys_g` (context to instant) are its ghost image.
- *What is verified.* Each push is followed by `ghost_read_request` at the same key (`LReadRequest`). Each
  `process_pending_reads` computes, over the spec's reads and `rkeys_g`, the last read keyed below the clock's quorum
  value, and records `LReadAnswer` up to it (`lemma_clock_quorum` gives the quorum). The single-voter path records
  its answer at once.
- *What is trusted.* K row 50: `drain_satisfied(q)` answers exactly the queued reads keyed below `q`.
- *What no invariant states.* That the code's queue is a part of the spec's queue, read for read, with the same key
  and read log id. The proof needs it for "a read the code answers is one the spec answers", and K row 50 does not
  say it. It holds for these reasons:
  - a push adds the same read to both;
  - `drain_expired` and `drain_all_with_error` remove from the code's queue only (answered with an error);
  - the spec empties its queue when the node stops leading, and so does the code. The only place the Engine drops
    its leader is `become_following`, which prepends `Command::FailPendingReads`; the executor (host,
    `raft_core.rs`) runs it by calling `fail_pending_reads`. A leader does not campaign (`do_elect` returns at
    once), so no other path leaves a leadership;
  - a restart loses the queue.
- *Assumption 1 (K row 50b, §10).* The executor runs `FailPendingReads` before the next
  `process_pending_reads`. Without it a read queued under one leadership could be answered under a later one, from
  a queue the spec no longer has. The port has `fail_pending_reads` but no caller: the executor is not ported.
- *The contexts.* `served_ctxs` and the counter `next_ctx_g` name the spec's reads; the code names a read by its key
  and sequence number. Nothing is lost for safety: the spec only asks that a new context is fresh.

**The durable prefix.**
- *Where the code keeps it.* `io_state.log_progress`: `accepted` (the io handed to storage) and `flushed` (the io
  storage reported). No clause compares `durable_len` with `flushed`.
- *Why none is needed.* The spec's `durable_len` moves with the step (a follower's log change is durable when its
  reply is sent; a campaign flushes the whole log), while the code flushes later. The gap is carried by the tickets
  (§4): every segment is a ticket whose dependency is the accepted io, certified when a flush report covers that
  io. A crash keeps the certified log and the released tickets only (`restart_cert`). So a `durable_len` the spec
  claimed early is in the certified log only once the io behind it flushed. `cover_ok` ties the open tickets'
  dependencies to the code's vote and accepted io; it is in `log_ok`, proved.
- *The one tie.* `leader_durable_ok`: the leader's own matching is at most `durable_len`. The leader counts itself
  toward a commit by that matching, and the spec's commit rule counts the leader up to `durable_len`.
- *What is trusted at a restart* (`restart_ok`, K row 41): the store holds the certificate's log to a length `n`
  with `durable_len <= n <= |log|`; and R1 (`out_claims_durable`): a ticket that claims durability and whose sends
  are out is covered by the durable io.
- *Assumption 2 (R1, already a row; restated).* R1 is the executor's order: a campaign's request leaves after
  `SaveVote`. It is the one place where "sent" and "durable" meet, and it is host code.
- *Assumption 3 (already K row 41).* `durable_len <= n`: the store really holds what a covered flush report said.
  This is the storage's contract, with K3 (the stored values are the log's).

**Reading.** Neither field hides a step that only compares ghost with ghost in the verified part. Both end at the
unported executor and storage: the order of commands (`FailPendingReads`, `SaveVote` before the send) and what a
flush report means. A port of the executor's command loop would turn assumptions 1 and 2 into proofs.

### 2.17 The storage channel: the commands recorded and certified at the queue (OCH-1, OCH-2, 2026-11-29)

The kinds of raft-rs's A26 for this case (`theory/contract-framework.md` §8.8). The messages had a record and an
interface (`hand_out`, §0.7 of the roadmap); the commands for the node's storage left by the same queue with nothing
said of them (`push_command` stated only that no message was handed out).

- **The storage commands** (`view::store_cmd`): the log store's (`AppendEntries`, `SaveVote`, `TruncateLog`,
  `PurgeLog`) and the state machine's (`StateMachine`: build or install a snapshot; `SaveCommittedAndApply`).
- **The record** (`EngineOutput::gstore`, `IoRec<Command>`): every storage command the Engine handed its runtime, as
  queued, in order. Extended by `EngineOutput::hand_store` only (the lint lists the field and the wrapper).
- **The interface.** `hand_store(state, cmd)` is `push_command` for a storage command. `push_command` and
  `prepend_command` now refuse one (`!store_cmd`), as they refuse a message (`!net_cmd`): so every command that
  enters the queue is a message through `hand_out`, a storage command through `hand_store`, or neither.
- **The certificate** (`view::store_cert(state, cmd)`, `hand_store`'s precondition): the command says what the
  node's state says at the moment it is queued —
  - `SaveVote { vote }`: `vote` is the node's vote (`state.vote.data`);
  - `PurgeLog { upto }`: `upto` is the node's purge target (`state.purge_upto`);
  - `AppendEntries { entries }`: the batch ends at the last id of the node's log (`state.log_ids.last_spec()`), for a
    follower's batch and a leader's.
  The node's state is the replay of its log (§2.15, §2.16), so these are statements against the log.
- **Proof.** Seven call sites. The vote and the purge needed nothing. The follower's append needed the list's last
  id from `extend_log_ids` (one postcondition, already true below). The leader's append needed the ids of the
  entries it builds (two loop invariant clauses in `leader_append_entries`). No solver budget moved.

**Not done.**
- The state machine's commands are recorded and carry no certificate (§2.19). (`TruncateLog` and the apply command:
  §2.18.)
- The record says what was queued, not what the host did with it: the queue is drained by host code outside the port
  (K rows 41, 42, 54). The other direction — the flush report, the apply report, the restart — is unchanged: contracts
  on trusted rows.
- The replies to clients (the responder queue) and the fields' visibility: §2.19.

**Verified.** All 159 modules of `ports::openraft`: 1,365 verified, 0 errors. Controls, seven, each rejected: a
storage command through `push_command`; `hand_store` not recording, recording twice; and the certificate turned into a
wrong claim at each of its four sites (the vote not the state's; the purge not the target; a follower's and a
leader's batch ending elsewhere).

**Gate.** `8adcafda`: six jobs pass, 10,632 verified, 0 errors, 0 notes.

### 2.18 The truncation's certificate, the apply command as a query, and the reports (OCH-3, OCH-4, 2026-11-29)

**[OCH-3] `TruncateLog { after }` certified.** Its certificate reads two states, the node's before the cut and after
it (`view::trunc_cert(pre, st, after)`; `hand_store` takes the earlier state as a ghost argument): `after` is an id the
log held, the ids up to it stand, and nothing is held past it; with no `after`, nothing is held at all. It holds under
the premises the id list's own contract has (the state well formed, the last index below `u64::MAX`), which
`truncate_logs` does not require. No proof was needed at the site beyond the list's postconditions.

**[OCH-4] The apply command is a query.** `SaveCommittedAndApply` never enters the queue: the host draws it from
`Engine::next_progress_driven_command(&self)`. It now states what it yields: nothing but the apply command, starting
at the submitted apply point (`io_state.apply_progress.submitted`). The range's end — the lesser of the accepted apply
point and the last id of the submitted log I/O — is not stated: the function computes it with `Option::and_then` over
a closure and `Ord::min`, which have no specification here, and a trusted wrapper for one clause was not worth a row.

**The reports from the storage: assessed, not recorded.** The other direction has three crossings.
- *The flush report* (`CoreProtocol::handle_local_io`): stated already, as IOMatch at the report (O10-13) — after it
  the sends owed to the flushed I/O are in the raw history (`released`) and no closable ticket stays open (`quiet`); the
  flush cursor stays or takes the reported I/O (`try_flush`).
- *The state machine's report* (`handle_state_machine_result`): moves the apply and snapshot cursors, which the
  invariant does not read (`lemma_inv_io_flush`).
- *The restart*: trusted rows (K rows 41, 42, 54).

A record of the reports would add the common form and little else: nothing new could be proved of a report (it is an
input), and a statement at the step that the record moves at the report alone needs a frame clause on every handler
the two functions reach — the cost the survey named (§8.8). What is missing is a host contract, not a proof: that a
reported I/O answers a command that was queued. With `gstore` there is now something to state it against; it is not
stated.

**Verified.** All 159 modules of `ports::openraft`: 1,365 verified, 0 errors. Controls, four wrong claims, each rejected: the
cut keeping one id past `after`; `after` not an id the log held; the query yielding another command; the apply range
starting at the accepted point.

**Gate.** `2dbc6740`: six jobs pass, 10,632 verified, 0 errors, 0 notes (on the branch; `main` has moved since, so
the merge needs a gate on the merged tree).

**Merge gate.** `b4e83bd2` (`main` at `d61386e0` merged in, no conflict): six jobs pass, 10,710 verified, 0 errors,
0 notes.

### 2.19 What is left of the channels, and why it is left (2026-11-30)

Three items of §2.17's list were tried or read through and are not done. Each is an exclusion with its reason, not
an open step.

- **The state machine's commands carry no certificate.** Tried for the install (`InstallFullSnapshot`: its I/O ends at
  the snapshot id the node accepted). The state machine's command type (`core/sm/command.rs`) is outside the verified
  region: its constructors are under `assume_specification` with no contract (`shims/verus_glue.rs`), so the
  verifier does not know which command `install_full_snapshot(..)` builds. A certificate would have to be written into
  those trusted specifications: a wider trusted row for one clause. The commands are recorded (`gstore`).
- **The replies to clients cross outside the port.** A write's reply is sent by host code: the carrier registers the
  client's responder at the entry's index (`write_entries`: `client_responders.push(index, tx)`, a queue under
  `assume_specification` with no contract), and the host drains the queue up to the applied index when the state
  machine reports (`drain_upto`, in the host: `scripts/bench/openraft/diff/port_prelude.rs` is one). A refused write is
  answered through `verus_glue::respond`, trusted. So no reply leaves through verified code, and there is no place in
  the port for a send record of them. A read's reply is the same (`PendingReadQueue`, trusted). What the port could
  state is the registration (the responder of payload `j` at the id of entry `j`); it reads the trusted queue's
  contract, which does not exist.
- **The fields stay `pub`.** `Engine`, `RaftState`, `EngineOutput`, `CoreProtocol`: every field, the three records
  among them. Unlike TiKV's sequential host (`tikv/coupling.md` §4.48), the records here are read by contracts in most
  modules of the port (the handlers, `engine_impl.rs`, `core/protocol.rs`, `coupling/*`, `exec_bridge.rs`), several
  through struct updates that name the field (`EngineOutput { gsent: .., ..pre.output }`, `lemma_inv_gsent`); behind
  closed accessors those lemmas lose their statement. The host code outside the port builds `CoreProtocol` by a
  literal and reads its fields (`port_prelude.rs`). What keeps the records is the lint: each is extended in its listed
  wrappers only (`scripts/io_boundary_lint.py`).

One thing would unlock more than any of the three: a frame for the records on every handler ("this step extends
`gstore` by these commands and nothing else"). With it the storage record could be stated at the step, as the send
record is (`sent_step`), and the reports could be recorded. It is the cost §8.8 named, and it is not paid here.

### 2.20 The entries handed to the log store, against the log: the leader's side (OCH-5, 2026-11-30)

**What was weak.** §2.17's certificate for `AppendEntries` says one thing of the batch: its last id is the last id
of the node's log. A handler that queued entries with other payloads, or other ids before the last, passed it. A
review of the channel work against raft-rs's A26 named this first (raft-rs states every entry handed out against
the replay).

**Why the certificate could not be made stronger where it stands.** Three facts of this port:
- the ghost log is recorded after the command is queued: `leader_append_entries` hands the command to `hand_store`,
  and its caller records the batch (`record_batch`) when it returns. At `hand_store` the replay does not hold the
  entries yet;
- the node's state holds the entries' ids only (`log_ids`), not their payloads: there is nothing in the code's state
  to compare a payload with;
- `Entry::new(log_id, payload)` stated the id and the membership of the entry it builds, not that it carries the
  payload.

So the statement belongs at the step that queued the command, after it has recorded the batch.

**What was built.**
- *The frame.* `out_frame` now says the storage record stays or grows (it said nothing of `gstore`; §2.19 named
  this frame as the cost not paid). `hand_store` states the growth. Thirteen files use the frame; four functions
  failed on the new clause, all callers of `hand_store`, and pass with its new postcondition. No solver budget
  moved.
- *The constructor.* `RaftEntry::payload_spec`, and `new` ensures the entry carries the payload it was built with.
- *The handler.* `leader_append_entries` ensures `batch_stored`: at the position the record had at the call, an
  `AppendEntries` whose entries are one per payload, with the ids the leader assigned (its committed leader id, the
  indices from `first` on) and the payloads handed in.
- *The step.* `CoreProtocol::write_entries` ensures `stored_held(state, gstore, j)`: the command queued here is an
  append whose every entry the log's replay holds at its index (`held_entry`, the predicate the stream requests
  already use: the entry's view at `index - 1`). From `lemma_stored_held`: the log grew by the batch's spec
  entries, the batch starts right past the log, at the leader's term.

**A view that did not agree with the record.** `ent_view` read a membership entry's value as
`payload_value(payload)`, an uninterpreted function; the leader records a membership entry with value 0
(`payload_entry`). The two agree only if `payload_value` of a membership payload is 0, which nothing stated. K row
57 (a stream request's entries are held by the log) assumed it without saying so for a membership entry. `ent_view`
now reads 0 for a membership payload. Not a wrong theorem: an unstated assumption, found by proving `held_entry`
instead of assuming it. The whole crate verifies with the changed view (10,713 verified, 0 errors).

**The follower's side.**
- *The accept.* `Engine::lemma_acc_held`, and `ghost_ae_accept` ensures it: after an accepted request is recorded,
  the log holds every entry of the request from the first conflict on, at its index (from the closed form of the
  log after an accept, `lemma_acc_log`). The entries before the conflict matched by id and are not written;
  that they are the log's is Log Matching, which nothing local proves, and nothing is said of them.
- *The handlers.* `do_append_entries` ensures the storage record's last command is the append of the entries it
  was handed. `FollowingHandler::append_entries` ensures: every entry present, the record is as it was; else its
  last command is the append of the entries from the first conflict on.
- *The step.* `Engine::append_entries` ensures `follower_append_held(state, g0, g)`: there is a position among the
  step's additions to the record (where the handler began) from which either nothing was queued, or the last
  command is that append, each of its entries held by the log (`stored_held`). Its resource limit (160) did not
  move.
- *Weaker than the leader's statement, and why.* Before the handler, the step calls `update_vote` and
  `ensure_log_consecutive`, which may queue a vote to save or a truncation; their contracts do not say they queue no
  append. So the statement is not "every append this step queued is held": it describes the record from the
  handler's start. The stronger form needs "queues no append" down `update_vote`'s chain (four or five functions);
  not done.

**Not done.**
- *The new leader's blank entry* (`Engine::establish_leader`): `leader_append_entries` states `batch_stored` for
  it; the step does not state `stored_held`. The function is private, at a resource limit of 300, and no caller
  reads such a clause.
- *The index and the position.* `stored_held` says the entry at index `i` is the replay's at `i - 1`; that the
  log store keeps it there is the storage contract.

**Verified.** `lemma_stored_held`, `LeaderHandler::leader_append_entries` (its module, 9 verified),
`CoreProtocol::write_entries`; `Engine::lemma_acc_held`, `Engine::ghost_ae_accept`, the follower's handler module
(8 verified), `lemma_follower_held`, `Engine::append_entries`; the whole crate after the frame, the constructor,
the leader's handler and the view: 10,713 verified, 0 errors. Controls
(`scripts/openraft_store_entries_negative_controls.sh`), seven. The leader's four: the old view of a membership
entry; the handler not keeping the payloads; the batch not starting past the log; the step's lemma told another
batch (four of four rejected). The follower's two: the lemma without the premise on the suffix; the step without the
handler's append (two of two rejected). A third was tried and is not counted: the accept claiming every entry of the
request held, not only those from the first conflict on. At the step and at the lemma the verifier ended at its
resource limit instead of failing an assertion: no verdict either way.

**Gate.** `a4490d7f` (`main` at `47f842ca` merged in, no conflict): six jobs pass, 10,720 verified, 0 errors, 0 notes;
logs in `~/gate-logs/openraft-append-cert-a4490d7f`. Branch `openraft-append-cert` pushed, not merged.

### 2.21 The application's requests: a client's write (OCH-6, 2026-11-30)

A26's *application in* for this case. A client's write reaches the node through `CoreProtocol::write_entries`,
which is handed the payloads, has the leader's handler assign ids and queue the append, and records the batch
(`record_batch`). Payloads and recording meet in one function, so the binding is a postcondition, not a call-site
argument.

- **The record** (`EngineOutput::greq`, `IoRec<Payload>`): every payload a client's write handed the node, in
  order. Extended by `EngineOutput::take_requests` only (the lint lists the field and the wrapper), called at
  the start of `write_entries`, whether the write is accepted or forwarded.
- **The frame.** `out_frame` says the request record is as it was. `push_command`, `prepend_command`,
  `postpone_command`, `hand_out` and `hand_store` state it; fifteen handler postconditions failed without those
  five clauses and pass with them. No solver budget moved.
- **IOMatch at the step** (`write_entries`'s postconditions): the request record gained exactly the payloads
  handed in; and when the write is accepted, the log's replay grew by exactly their spec entries, in order, at
  the leader's term (`batch_entries`: a membership payload as the configuration entry, any other as its value).
  With §2.20: what the application handed in is what the log gained and what the log store was handed.

**Not done.**
- A forwarded write (`r` is `None`): the record has the payloads; that the log did not move is not stated here
  (the step's `log_grows` allows no shrinking, not no growth).
- The payload's value is an uninterpreted reading of the bytes (`payload_value`), as for the messages: the
  statement is that one reading is used throughout, not what a payload means.
- Reads (`PendingReadQueue`, trusted), the replies to clients (outside the port, §2.19), membership changes
  requested through the public API before they become a payload.

**Verified.** The whole crate: 10,722 verified, 0 errors. Controls
(`scripts/openraft_store_entries_negative_controls.sh`, 7 and 8): `write_entries` without the wrapper's call; the
log said to have grown at the next term.
Two of two rejected.

**Gate.** `193d6e8d`: six jobs pass, 10,722 verified, 0 errors, 0 notes; logs in
`~/gate-logs/openraft-append-cert-193d6e8d`. Branch `openraft-append-cert` pushed, not merged.

### 2.22 The channel table: how the host reaches the node (OCH-7, 2026-11-30)

raft-rs's A26-5 classifies every position of a sealed public API (`scripts/raftrs_channel_lint.py`). This port has
no sealed surface: the carrier's and the Engine's fields are `pub` (§2.19), and the host is upstream's `RaftCore`
text outside the verified region (`scripts/bench/openraft/diff/port_prelude.rs`). So the positions here are the
accesses that host makes: every distinct `core.<path>` it writes, a call or a field.

- **The table** (`scripts/openraft_channel_lint.py`; `--table` prints it). Four kinds: `step` (a verified function
  of the port whose contract keeps the invariant; the note says which records its contract speaks of), `read` (the
  host reads the node's state directly; nothing states the value as a projection of the replay), `write` (the host
  writes the node's state or drains one of its queues directly), `config`.
- **The lint** (lint job of `scripts/ci_local.sh`, CI). Fails when the host makes an access the table does not
  list, when the table lists one the host no longer makes, or when a `step` names a function the port does not
  have.
- **The count.** 40 accesses: step 17, read 11, write 10, config 2. The 21 reads and writes are the open
  positions.
- **The writes**, the ten ways the host changes the node outside the verified region:
  - it queues the reply to a vote or pre-vote request itself (`output.push_command(Command::Respond { .. })`);
  - it takes the deferred replies that are due (`pending_responds.drain_satisfied`) and the client responders up to
    the applied index (`client_responders.drain_upto`, `drain_from`) and sends them;
  - it moves the three I/O progress cursors when it runs a storage command (`log_progress_mut`,
    `apply_progress_mut`, `snapshot_progress_mut`, each `.submit(..)`), records a purge as done
    (`io_state_mut().update_purged`), ends a vote's lease (`vote.disable_lease`);
  - it calls a handler on the state and the output directly (`SnapshotHandler::trigger_snapshot`).
- **One mismatch the table brought out.** `push_command` refuses a command that carries a message (`!net_cmd`,
  O14: "a command that carries a message goes through `hand_out`"), and `Command::Respond` is one. The host queues
  the vote reply through `push_command` all the same; it is outside the verified region, so nothing checks the
  precondition. No record is wrong by it: the reply's components joined `gsent` when `handle_vote_req` returned
  it. But the port's rule "no message enters the queue but through `hand_out`" is a rule the verified code keeps
  and the reference host does not. Either the vote reply should have its own queueing function (stating that the
  reply is the one just returned), or the precondition should say what it means. Not changed here.
- **What the table is and is not.** It is complete against the `core.` accesses of that one file, by the lint.
  It does not see an access through another name (an alias of `core.engine`, a field copied out), another host,
  or what a `read` is then used for. The kinds were assigned by reading each function's contract; the records
  named in the `step` rows were checked against the contracts' text (three notes were wrong at first: the pre-vote
  request is not on `grecvd`; `send_heartbeat` hands nothing out; the carrier's AppendEntries step does not itself
  state the stored entries).

**Gate.** `ec725b28`: six jobs pass, 10,722 verified, 0 errors, 0 notes; logs in
`~/gate-logs/openraft-append-cert-ec725b28`.

### 2.23 The door closed: `Node`, and the host through it (OCH-8, 2026-11-30)

§2.22 listed how the reference host reaches the node; ten of the forty ways were writes of the node's state from
outside the verified region, and nothing but a lint over one file kept the list from growing. This step puts the
compiler there (user's decision, 2026-11-30).

- **`Node`** (`core/node.rs`, port-own). It wraps the carrier (`CoreProtocol`) in a private field. Its module is
  the only one that can name the field, so a host cannot reach the Engine, its state, its output or the queues,
  even a host compiled into the crate (the differential harness is mounted inside the port's module tree). The
  carrier and the Engine keep their `pub` fields for the port's own contracts (§2.19: closing those was tried and
  given up); what is closed is the way from a host to them. A host that writes `core.inner` does not compile
  (checked: `error[E0616]: field inner of struct Node is private`).
- **The interface.** 39 functions, each forwarding, each with a kind in its comment: `step` 22 (a verified
  function of the port whose contract keeps the invariant; the command queue's pop, reorder and put-back are among
  them), `read` 6 (`id`, `leader_ref`, `is_candidate`, `state`, `io_state`, `earliest_read_deadline`), `write` 9,
  `config` 2. The constructor builds the Engine and the queues; the host supplies the state it read from storage.
- **The nine writes**, trusted pass-throughs, by name: `queue_vote_reply`; `take_satisfied_responds`,
  `take_responders_upto`, `take_responders_from` (the replies leave the node); `submit_log_io`, `submit_apply`,
  `submit_snapshot`, `update_purged`, `disable_vote_lease`. §2.22's tenth, the snapshot handler called by the host,
  is a step now (`trigger_snapshot`: the handler is verified; the host no longer holds its two arguments).
- **The reference host** (`port_prelude.rs`, and the driver `diff_common.rs` it shares with the original's side)
  goes through `Node` only. The driver's eighteen direct accesses became ten prelude functions with the same names
  on both sides; the original's side keeps upstream's text in them.
- **The lint** (`scripts/openraft_channel_lint.py`, rewritten): `Node` has one private field and no `Deref`; no
  function returns a `&mut` into the node; every function has a kind; the `read` and `write` functions are the
  ones listed by name in the lint, so a new one changes that file; the host files name neither the carrier nor
  the Engine. `--table` prints the functions by kind. §2.22's table over the host's accesses is replaced by it.

**What it does not do.**
- The wrapper is outside the verified region and restates no contract: a `step`'s preconditions are the host's
  to meet, as they were. (raft-rs generates verified wrappers that carry the contracts; not done here.)
- `state()` hands out `&RaftState`, whose fields are `pub`: the host can read all of it. A shared reference,
  so no write; but no projection of the replay is stated for any of the six reads.
- The nine writes are as trusted as before; they are now nine named functions.
- The other host, upstream's runtime over the port (`scripts/bench/openraft/fork/`, the performance
  evaluation's), is generated separately and still reaches the carrier directly. Not converted.
- A host can still build a carrier of its own from the port's public types; the lint refuses it in the reference
  host's files only.

**Checked.** The port's side of the harness, built with the host before and after: 72 runs (3 and 5 nodes, the 18
scenarios, two seeds, 2,000 steps; 786,375 trace lines), byte-identical. The main crate type-checks with
`core/node.rs`. The harness against the pinned original: see `port-audit.md` §22.

### 2.24 Inside the door: four queries and five reports verified (OCH-9, 2026-11-30)

§2.23 left six reads with no projection and nine writes as trusted pass-throughs. Nine of those fifteen are now
verified functions of `Node` (a `verus!` block of `core/node.rs`; `Node` has a closed specification view, the
wrapped carrier).

- **Queries** (verified; under the Engine's invariant the value is stated against the replay of the ghost log):
  - `vote_ref`: the vote; its leader id, encoded, is the replay's current term;
  - `is_leader`: whether the replay's role is the leader's;
  - `is_candidate`: for a node that does not lead, whether the replay's role is the candidate's;
  - `last_log_id`: its index is the length of the replay's log (0 for none).
  The host uses them where it read `state().vote_ref()`, `state().last_log_id()`, `leader_ref().is_some()`.
- **Reports** (verified; the Engine's invariant is kept, the ghost log and the output are as they were):
  - `submit_log_io`, `submit_apply`, `submit_snapshot`: the host submitted the I/O a storage command stands
    for; the progress cursor moves to it. Precondition, the host's part: the cursor does not go back
    (`cursor_le`, the cursor's own contract);
  - `update_purged`: the purged id is recorded;
  - `disable_vote_lease`: the lease ends, the vote stays.
  That the invariant survives them was known as frame lemmas (`lemma_inv_io_flush`: it reads no submitted cursor
  and not the purged id; `lemma_inv_vote_lease`); the functions make it a contract a host is held to.
- **The count** (`scripts/openraft_channel_lint.py`): 42 functions: step 22, query 4, report 5, read 4, write 4,
  config 3. Eight open.
- **The four reads left**: `leader_ref` (the leader's progress and vote: the host's heartbeats and metrics),
  `state` (the whole state, read-only: the metrics line, a log id by its index, the cluster commit, the
  membership), `io_state` (which commands and replies are due), `earliest_read_deadline`.
- **The four writes left**, all about a reply: `queue_vote_reply` (the host queues the vote reply; verifying it
  means showing the reply's binding, which the invariant asks of every queued reply, at a function that has both
  the request's step and the queueing: not done) and the three takes (`take_satisfied_responds`,
  `take_responders_upto`, `take_responders_from`: the replies leave the node).

**Not done.** The 22 steps still forward from outside the verified region: their contracts are the callees', not
restated on `Node`. A verified host could use the nine functions above; there is none.

**Verified.** `ports::openraft::core::node`: 9 verified, 0 errors, 0 trigger notes. The port's side of the
harness with this host against the traces of the host before §2.23: 72 runs, byte-identical.

**Gates.** `e06400bc` (§2.23): six jobs pass, 10,722 verified, 0 errors, 0 notes
(`~/gate-logs/openraft-append-cert-e06400bc`). `c64dcc7b` (this section): six jobs pass, 10,731 verified, 0 errors,
0 notes (`~/gate-logs/openraft-append-cert-c64dcc7b`).

### 2.25 The replies' exits: the deferred replies and the vote reply (OCH-10, OCH-11, 2026-11-30)

Of §2.24's four writes, the two that concern a reply to another node are verified functions of `Node` now. None of
them writes the ghost log: a reply's `Send` is recorded when the Engine decides it (or released into the raw history
when its io's flush is reported). What was unverified is that what the host takes is what was decided, and no
earlier than its condition allows: IOMatch at the exit.

**The deferred replies** (`Node::take_satisfied_responds`, kind `release`).
- `engine/pending_responds.rs`, port-own `take_satisfied`: one phase of upstream's drain as a verified loop
  (`pop_if_satisfied` until it yields none). What left is a front part of the queue, each reply with a condition
  at or below the cursor; the rest stays.
- `Node::take_satisfied_responds` runs the four phases in upstream's order and returns the four lists. It ensures:
  the Engine's invariant (`lemma_inv_pend_taken`: the replies that stay were bound, nothing else reads the queues);
  and `taken_ok` of the log-io queue, the one the invariant binds (the replies to AppendEntries and vote requests):
  each reply that left has its io at or below the flushed cursor (`releasable`), and, *the state being quiet*, its
  message is in the raw history (`theorem_respond_release`, which was a theorem about a call the host made and is
  now the postcondition of that call).
- *Quiet is a premise, not an invariant (until §2.26, which makes it one and drops the condition).* `quiet` (no ticket left open that the flushed io closes) is what the
  flush report's step ensures of a node that does not lead (`handle_local_io`). The reference host drains after
  every notification, not only that one. So "no reply leaves before its condition" is proved of every drain;
  "its `Send` is in the log when it leaves" is proved at the drains that follow a flush report. That every step
  boundary is quiet is likely and not proved.
- Nothing is said of what leaves the other three queues (log flush, apply, snapshot): the invariant does not bind
  them.

**The vote reply** (`Node::vote_request`, `Node::pre_vote_request`, kind `step`).
- Upstream's `RaftCore` handles a vote request in two moves: the Engine's step, which returns the reply, and a
  `Command::Respond` it builds and queues. The host did both, the second through `push_command`, whose
  precondition refuses a reply (§2.22). Each is one verified function of `Node` now, with the queueing through
  `EngineOutput::push_returned_reply` (port-own; the reply's message was recorded when the step returned it, so
  nothing joins a record). The function ensures the Engine's invariant after the queueing, which asks that the
  queued reply be bound (`last_resp_bound`): for a vote reply, held for the vote's flush, what `handle_vote_req`
  ensures of the reply it returns.
- **What this found.** `pre_vote_request`, written the same way, failed at the binding. The invariant's clause for
  a queued reply (`resp_bound_at`) reads a `Respond::Vote` as the specification's `VoteResponse`. A Pre-Vote reply
  is the same Rust value, read as another message (`prevote_resp_view`: the share at 0/0), and its request's step
  records that one. So with a Pre-Vote reply in the queue the invariant's clause was false. Nothing noticed: the
  reply was queued by the host, outside the verified region, and the host pops it before the next step, so the
  invariant held again by then. During that window every step's precondition was assumed, not true. The clause now
  has the case: a reply with no condition may be a recorded Pre-Vote reply. One lemma had an assertion written for
  the old clause; nothing else moved (whole crate after the change: 10,738 verified, 1 error, that assertion).

**The count** (`scripts/openraft_channel_lint.py`): 41 functions: step 22, query 4, report 5, release 1, read 4,
write 2, config 3. Six open: the four reads of §2.24, and the two takes of the client responders
(`take_responders_upto`, `take_responders_from`), whose replies say what the application's state machine
computed.

**Verified.** `take_satisfied`, `Engine::lemma_inv_pend_taken`, `Engine::lemma_taken_ok`,
`Engine::lemma_resp_bound_same_tl`; `ports::openraft::core::node`: 12 verified, 0 errors, 0 trigger notes. The
port's side of the harness with this host against the traces of the host before §2.23: 72 runs (the Pre-Vote
scenarios among them), byte-identical. Controls (`scripts/openraft_exits_negative_controls.sh`), four: the binding
without the Pre-Vote case; the vote reply queued with no condition; a taken reply said released in any state;
taking said to keep the whole queue.
Four of four rejected.

**Gate.** `664f50a5`: six jobs pass, 10,739 verified, 0 errors, 0 notes; logs in
`~/gate-logs/openraft-append-cert-664f50a5`.

### 2.26 Quiet is the invariant's: a reply's `Send` is in the log when it leaves (OCH-12, 2026-11-30)

§2.25 proved "a taken reply's message is in the raw history" at the drains that follow a flush report only,
because `quiet` (nothing closable is open, and every ticket whose release io has flushed has its sends recorded)
was a postcondition of that one step. It is now a conjunct of `RaftState::log_ok`, so of `Engine::inv`, and the
condition is gone: `taken_ok` and `theorem_respond_release` hold in every state of the invariant, at every drain.

**How.** `quiet` reads two things: the ticket history and the flushed cursor
(`io_state.log_progress.flushed`).
- *The ticket history.* Every ticket operation already ensured `quiet` after it (`tick_post`); nothing to prove.
- *The cursor.* `log_ok = log_ok0 ∧ quiet`, with `log_ok0` the conjuncts before. The frame lemmas that carry
  `log_ok` across a change of the code's state (`lemma_vote_raised`, `lemma_vote_moved`, `lemma_acc_moved`,
  `lemma_log_ok_wf`, `lemma_log_ok_revote`, `lemma_inv_io_flush`, `lemma_inv_frame_misc`, `lemma_log_ok_moved`,
  `lemma_inv_snap_change`) gained one premise: the flushed cursor is the same. 47 contracts of the handlers that
  said "the ghost state is as it was" say "and the flushed cursor" beside it, and six ghost steps
  (`ghost_vote_req`, `ghost_vote_resp_reject`, `ghost_adopt_vote`, `ghost_higher_vote`, `ghost_ae_vote`,
  `ghost_snap_install`) ask that it has not moved since the state they were handed.
- *Where the cursor moves.* `ghost_settle` asks `log_ok0` and gives `quiet`; `lemma_inv_flush_settled(pre, mid,
  post)` is the invariant across "the cursor moved, then the settle".

**What this found.** The text of `quiet` said the flushed cursor moves only at the flush report
(`handle_local_io`), which settles. It moves at a second place: the completion of a snapshot install
(`handle_state_machine_result`, the `InstallSnapshot` branch, `log_progress.try_flush(IOId::Log(..))`), with no
settle. After that step a ticket whose io the install's completion flushed stayed open, and a reply waiting on it
could be taken with its `Send` still owed, not in the raw history. Nothing noticed, because quietness was asked of
nobody there: the proof of the invariant with `quiet` in it failed at exactly this line. The branch settles now
(ghost code only: the executable text is as it was). No trace differs.

**Proof cost.** Two proofs that unfold the invariant went over the default resource limit with the wider
`log_ok`: `ghost_snap_stale` hides `quiet` (it uses none of it), `lemma_accept_comps`, at the limit's edge
before, has `rlimit(30)`.

**Not covered still.** The three other queues (log flush, apply, snapshot); the client responders.

**Verified.** Whole crate: 10,740 verified, 0 errors. The port's side of the harness against the traces of the
host before §2.23: 72 runs, byte-identical. Control 3 of `scripts/openraft_exits_negative_controls.sh` replaced:
`log_ok` without `quiet` (as before this step), `theorem_respond_release` must fail.
Four of four rejected.

**Gate.** `495ce5e2`: six jobs pass, 10,740 verified, 0 errors, 0 notes; logs in
`~/gate-logs/openraft-append-cert-495ce5e2`.

### 2.27 The storage's side stays the host's: two reports trusted (OCH-13, 2026-12-01; decided, not done)

What the node hands its store is recorded and certified (§2.17, §2.18, §2.20). What comes back is trusted, at two
places, and stays so by decision (2026-12-01): they are rows of the host's contract.

- **The flush report** (`handle_local_io`). The host says "io X is flushed". The code reads X as an id of the
  leader's log (K row 35). Nothing asks that X answer a command the node handed out.
- **The restart** (`Engine::restart_ok`, K rows 41, 42, 54). The host rebuilds the state from its store. That the
  store holds what the recorded commands wrote is assumed, not derived from `gstore`.

**What was tried.** The first: `UpdateIOProgress` as a storage command (its io comes back as a report too), the io
of a command (`cmd_io`), the premise "the reported io is a recorded command's" (`reported_in`), and two invariants
of the record (a recorded log io under the leader's vote names an id of its log; a recorded io's vote is at most
the node's). Whole crate: 10,713 verified, 27 errors, one cause. The handlers say of the storage record "as it
was, or it grew" (`out_frame`), not what it gained; an invariant over the record cannot be re-established for
commands nobody named. It needs the frame the send record has (`sent_step`, stated on about 60 functions): "this
step added these commands, at this state". §2.19 named that cost; it is still not paid. The restart needs the same
frame and a model of the store on top (the store is the fold of the recorded commands; the fold is the node's
state).

**Why it is left.** Days of proof, each new conjunct of the invariant at the solver's limit somewhere (§2.26 met
two), for four trusted rows whose content a host can check by reading its own store. raft-rs has the result for
this kind (`raftrs/roadmap.md`, A26-3b: the restart from the record). The cut is kept nowhere: it did not verify.

### 2.28 The whole-state read is gone: three more queries (OCH-14, 2026-12-01)

`Node::state()` handed the host the whole `RaftState`, read-only. It is removed. What the reference host read
through it is now:

- **Queries** (verified in `Node`; the value stated against the replay under the Engine's invariant):
  - `log_id_at(index)`: the id the node holds at an index. With room in the log (`has_room`, every step's
    premise), at an index the log holds, its leader id, encoded, is the term of the replay's log there
    (`log_ids_agree`);
  - `committed`: the local commit; its index is the replay's commit index (0 for none);
  - `cluster_committed`: for a node that leads and a cluster commit of its own vote, not above the local commit
    (`lead_cc_e`). For a node that does not lead nothing is stated here (`cc_e` relates it to the accepted id,
    not to a replay field).
- **Reads** (no projection stated), narrower than the state:
  - `membership_ref`: the effective and committed configuration (the session id, the voters, a node's address).
    The invariant ties it to the replay's log (`mem_ok`); the getters the host calls on it have no contract here;
  - `server_state`: the state the node computed for itself, for the metrics line.

**The count** (`scripts/openraft_channel_lint.py`): 45 functions: step 22, query 7, report 5, release 1, read 5,
write 2, config 3. Seven open: the reads `leader_ref`, `membership_ref`, `server_state`, `io_state`,
`earliest_read_deadline`, and the two takes of the client responders. One more read than before, each of a part
where there was the whole.

**Verified.** `ports::openraft::core::node`: 15 verified, 0 errors, 0 trigger notes. The port's side of the
harness with this host against the traces of the host before §2.23: 72 runs, byte-identical. Controls
(`scripts/openraft_exits_negative_controls.sh`, 5 to 7): the term claimed at an index the log does not hold; the
commit claimed one above the replay's; the cluster commit's bound claimed of a node that does not lead.
Three of three rejected.

**Gate, and the merge.** `1a2e3231` (this section on top of §2.20 to §2.27): six jobs pass, 10,743 verified,
0 errors, 0 notes; logs in `~/gate-logs/openraft-reads-1a2e3231`. Before the merge the earlier controls were run
again: the stored entries 8 of 8, the I/O boundary 19 of 19, the exits 7 of 7, all rejected.

## 3. The invariant

`inv(eng) = wf ∧ gate ∧ c_ok ∧ coupled ∧ log_ids_agree ∧ grant_ok ∧ role_ok ∧ wire_ok ∧ log_inv ∧ certs_ok`:
`wf` is O3's `Engine::wf`; `gate` the first cut's configuration (adv, static voters, K1, K8); `coupled` is
`replay(log) == α(eng)`; `role_ok` the frozen views' agreement; `wire_ok` E1 over the output queue; `log_inv` the
spec's (every closed segment refines); `certs_ok` §4. Every Engine entry point and carrier method
`requires inv ∧ its B/K rows` and `ensures inv`. This also takes over O3's open item: `wf` preserved at every
entry point (it is a conjunct of `inv`).

The plan was to discharge the 27 boundary rows of O3 (`port-audit.md` §10.2) here, each from the coupling: the B
rows from `coupled` and the spec invariants the composition gives, the S rows from the shadow log and the log-id
agreement; the K rows stay host contracts.

**As built (checked 2026-10-31, `contract-audit.md`).** Only rows 6 and 7 are proved in the code. The other 25 are
still trusted: rows 1–5, 8 and 10–27 are `boundary_row` calls, and row 18 goes through `check_host`. Row 9 is false
and is now finding row 5. The coupling argues several of them (rows 4, 21, 25–27 below), but the handlers they sit
in do not take `inv`, so each call still stands. Removing a call means threading the fact into its handler's
precondition from the carrier. Proved since, by that route or a new invariant: rows 2, 10–12, 14–16, 19–21
(2026-10-31), 3, 4, 13, 22, 23, 26 and 27 (2026-12-05), 24 (2026-12-14: `Engine::wf` gains `round_member`, §2.9);
row 17 is a precondition of the write path since 2026-12-05; `contract-audit.md` §9 keeps the current list.

## 3b. The proof in the paper's terms (O10-13, 2026-10-26; the O10-11 text is in the branch `openraft-reflex`)

Reflex §4 states a per-step obligation in three clauses. Here is where each lives in this port, step by step
(a step = one Engine entry point or `RaftCore` method; every one `requires inv` and `ensures inv`, §3). The
ghost log is a *ticket history* (`coupling/tickets.rs`, library `protocol/ghost_log_tickets*.rs`): a record of
every write and send in the order it happened (the raw history), a ledger of open tickets (one per step whose
outputs the host still holds), and the certified log of the closed tickets. Three readings of it appear below:
`view(tl)` (the certified log, then every open group as if closed; it replays to the raw state), `cert(tl)`
(the certified log), `raw_recorded(tl, m)` (a `Send` of `m` in the raw history).

| Clause | What it says | Where it is proved |
|---|---|---|
| **Couple** | after the step, `replay(glog) == α(eng)` (`coupled`) with the port's bookkeeping clauses that make α well defined (`log_ids_agree`, `gate_log`, `mem_ok`, ...); `glog` is the sequential view, which replays to the raw history's state (`tl_ok`), so this is a clause over what happened | the `ghost_*` operations of `coupling/*.rs` open the step's tickets (`record_segment_if`, `ghost_extend`) and re-establish `inv_g1` at the step's end; the lemmas `lemma_*_post`/`lemma_inv_*` per path |
| **IOMatch** | every message the host physically sends was recorded as a `Send` *by the time it leaves*, and every message consumed was recorded as the opener | inbound: the entry point's precondition names the request and the opener is `Recv` of its view (B/K rows 29, 32, 36, 47); outbound, sent at the step (a refusal, a leader's streams, the vote request): `raw_recorded` at the step (`ghost_reject`, `ghost_send_all`, `ghost_campaign`); outbound, held by the host for an io's flush (the follower's append reply, the vote reply, the echo): `reply_bound(dep, m)` at the step (`append_entries`, `handle_append_entries`: raw-recorded already, or *owed* by the ticket on that io) and `released` at the flush report (`handle_local_io`: the owed sends of every ticket the io covers are raw-recorded now, where the host sends them); the binding is an invariant clause (`resp_ok`: every queued and every pending reply is bound under its condition, kept across steps and ticket operations) and `theorem_respond_release` states it at the host's send point (a pending reply whose io the flushed cursor covers, `pop_if_satisfied`, is raw-recorded). `wire_ok` (`SendVote`, over the view) stays as before |
| **LogRefines** | every certified group is a spec step from the state the groups before it leave (LogLegal: the library's `log_legal`), in the order the tickets opened, and the grouping is valid (GroupValid: `group_valid`; the two are `ticket_ok`, see `../verification-guide.md` §7); the view is a well-formed, routed, closed log too | `log_ok` (gstate.rs) = `tl_ok` (the library's `ticket_ok` + the port's ledger clauses) and the view's sequential facts, kept by every operation through `tickets.rs`; the composition theorem (`compose_bridge.rs`) reads the nodes' *certified* logs |

**The entry theorem for one node (2026-11-26).** `Engine::theorem_node_refines` (`compose_bridge.rs`): at a handler
boundary (`inv`), the certified log `gcert` and the sequential view `glog` (every open ticket as if closed, with all its
sends) each read at its boundaries is a behavior of the node's RaftOR specification. It is the library's
`theorem_log_refines` applied to the two certificates `lemma_node_cert` gives (`node_cert` holds `log_inv` and
`fully_closed`). The port's top theorems do not use it: the composition and run theorems (`theorem_openraft_safety`,
`theorem_exec_openraft` and its variants) state the cluster's interleavings, which is more; this states the
single-node reading. Gate green on `213ea092` (10,623 verified, 0 errors, 0 trigger notes; logs
`~/gate-logs/openraft-log-refines-213ea092`).

**Two moments, two ios.** A step records its opener and writes when it runs; its sends when the host sends
them: at the step, or at the flush report of the io the host's reply condition names (`Open.rel`; `Open.sent`
records where). The ticket is certified when the host reports the io it depends on flushed (`Open.dep`, the
accepted io, monotone across the open tickets by construction). A settle (`ghost_settle`) releases every
ticket whose `rel` is covered, then closes in opening order every leading ticket whose `dep` is covered: the
recorded sends are pulled back into the group (the swap: a `Send` commutes with everything recorded after the
group's writes, `ticket_close_group` under `swap_ok`), and the group is certified at the ticket's place. For
the append reply the two ios coincide; for a vote refusal behind unflushed appends they do not (the host
releases it on the vote's io), which is why they are two fields. A step that depends on
pending writes (a heartbeat behind an unflushed append, a commit learned, a vote) is a ticket behind it and
closes at the same flush. The specification's order is the opening order; no ticket is re-validated. Nothing
is certified before its io is durable, so the certified log is the durable prefix of the history by
construction, and a restart resumes from it (§4). This is the paper's S4 rule, literally; O10-9's early
certification with owed effects (branch `openraft-reflex`) is the other reading of the same code.

## 4. Persistence (S8), as built (O10-13)

**No marks, no separate certificates.** The certified log *is* the durable point: a ticket closes only when
the host reports its io flushed, so `cert(tl)` holds exactly the steps whose writes are on disk and whose
outputs have left (the sends of a certified group are raw-recorded sends). openraft's io cursor is one monotone
sequence over log and vote ios (`flushed ≤ submitted ≤ accepted`); `releasable(dep, flushed)` compares a
ticket's io with the reported one. **Honest and early, still.** A follower's step claims
`durable_len := log.len()` at the accept (the spec's `LFollowerAppendEntries`), before the flush; the claim is
certified at the flush. A leader's `durable_len` advances at the flush report (`ghost_flush_to`, `LFlush`). The
leader's streams send before its own flush, so its tickets carry their sends at the open (`owed = false`) and
close at its flush: the same rule, no second regime.

**The restart** (`restart.rs`, K row 41 restated in §10): the host hands in the crashed incarnation's ghost log
`k0` and the io `io` its store holds flushed; the certificate is `restart_cert(k0, io)` = the certified log after
settling `k0` up to `io` (the tickets that io released close; the rest are discarded with their unflushed
writes). The row that makes this honest is explicit in `restart_ok`: **every message the crashed incarnation
sent is in the certificate** (`raw_recorded(k0, m) ==> recorded(restart_cert, m)`). It fails, and the restart
is excluded, exactly in the cases O10-9 kept as lossy windows: a reply that left at once (a conflict reject)
behind an append whose io never flushed, and a leader's streams' messages sent before a flush that never came
(the resume guard `sent_len <= durable_len`, finding rows 1 and 2, F-O2, remains). `ghost_restart` rebuilds a
ticket history from the certificate (`tl_of_log`: `ticket_extend` from the empty history), records `LFlush`
to the stored length and `LRestart`; nothing is flushed yet in the new incarnation, so those two are open
tickets until its first flush report, and the certificate is a prefix of its certified log. The vote io id
mismatch (the Engine accepts a committed vote's io as `Log(v, None)` while the host reports `Vote(v)`, finding
(ii) of the roadmap) is untouched: a ticket on such an io closes with the next log io's report.

## 5. Order of the work

| Step | Content | Estimate |
|---|---|---|
| O4-1 ✅ | Scaffolding: the ghost fields, `rank`/`enc` and `lemma_enc_order`, `LogIdList::at_spec`, `α`, `inv`'s skeleton, the ghost operations (from raft-rs `coupling.rs`), the diff-2 lint for openraft; `initialize` closes `LInit`/`LLoadConfig` | 4–5 days |
| O4-2 ✅ | The vote path: `handle_vote_req` (`LGrantVote`/`LRejectVote`), `elect`/`do_elect` (`LTimeout`, S2), `handle_vote_resp` (`LReceiveVoteGranted`/`LStepDown`), Pre-Vote (S1), `establish_leader` (`LBecomeLeader` + `LClientRequest`) | 4–5 days |
| O4-Q (election ✅) | `VecProgress`'s quorum soundness: `grant_by` and the commit computation answer "a quorum of the voters" in the spec's sense (boundary row 30, rows 12/21's commit rule) | 2–3 days |
| O4-3 | The leader path: `leader_append_entries` (`LClientRequest` ×k), `Replicate`/heartbeat (`LSendAppendEntries`, E1 with K5), `update_matching` (`LHandleAppendResponse`, `LAdvanceCommitIndex`), `update_conflicting` (`LHandleAppendReject`); rows 9–16 | 5 days |
| O4-4 | The follower path: `handle_append_entries` (`LFollowerAppendEntries`/`Heartbeat`/`StaleAppend`, `LRejectAppendEntries`; S3, S4, S6); rows 4, 25–27 | 5 days |
| O4-5 | Snapshots and purge: `install_full_snapshot` (`LInstallSnapshot`, S5), `ReplicateSnapshot` (`LSendSnapshot`), purge (a view); rows 1–3, 5–8, 19–20 | 3–4 days |
| O4-6 | Persistence and restart: certificates, `LFlush`, `startup` (`LRestart` and the resume guard), the deferred commit of §2.4; rows 12, 21 | 4–5 days |
| O4-7 | Reads (S7) in the carrier; transfer leader; `refresh_server_state` (`LStepAside`); the remaining rows | 3–4 days |

About five weeks, against the roadmap's 3–4: the shadow log and the carrier's read path are work raft-rs did not
have. Each step ends at 0 errors on pinned and rolling, with no auto-chosen trigger, and is committed on its own.

## 6. Pure additions (diff-2)

`scripts/port_diff2_lint.py` is generalized to take the port directory and base: for openraft the base is
`0de40df5`, and the exempt files are the new coupling module (`src/ports/openraft/coupling/`) and the shims. Every
line added to a seeded file must classify as ghost (proof block, `Ghost(..)`, requires/ensures, spec/proof fn,
ghost op call); exec changes need a registered T tag. Since the port is seeded, the instrumentation lives in a
seed table (`scripts/port_openraft_o4.py`), so the lint runs on the regenerated files.

## 7. Open points (decided as the work reaches them, recorded here)

- K10 (a transfer-induced election skips the voter check): a row or a run-time check.
- B row 5's membership half at the snapshot site (`install_full_snapshot`'s conflict cut, `truncate_logs(committed.next_index())`
  requires `since >= committed_membership.next_index()`, openraft's own `debug_assert`): a follower that took two
  membership entries in one batch with a lagging commit (`append` marks the first committed, the stream's commit
  may lag) has its committed membership entry above its commit; a conflicting snapshot then cuts below it and the
  assertion fires (release builds revert to the committed one and reinstall it from the snapshot). O8-3d does not
  read that row: the membership proof uses B row 47's "a conflicting snapshot lies above the committed membership
  entry" instead. Whether to report it with F-O4's "also found" (findings.md) is open.
- The proposal's parent-committed guard (`LProposeConfChange`: `conf_index <= commit_index`): openraft's
  `ensure_committed` passes when the effective membership is the committed one, and the committed one is
  *inferred* (`MembershipState::append` marks the previous entry committed; a cut makes the effective one the
  committed one). A leader elected right after such a cut can propose a child whose parent it has not committed
  locally (the parent is committed in the cluster: the leader that appended its successor had committed it). The
  spec's guard is local, so the port cannot discharge it as a B row in that run. Decided 2026-10-10 (the user): a
  spec state component for the inferred-committed configuration entry, `conf_committed` (S9 §4f), built with its
  invariant and coupled; the guard reads it. Built at O8-3d part 3: `write_entries` requires it for a membership
  payload (`ensure_committed`'s postcondition on both carrier paths).
- Whether `next_g` can be a view of `searching_end`/`inflight` instead of a ghost (V3).
- ~~Whether the read queue's ghost fields stay in the carrier~~: on `RaftState` with the rest (O4-1).
- ~~Leader restore at term 0~~ (decided in O4-6 part 2): `initialize` commits the vote `(0, self)`. A node that
  restarts before its first election finds a committed vote naming itself and, with `enable_leader_restore`,
  resumes as leader of the term-0 ballot, which reads as spec term 0. The spec has no leader at term 0, and making
  one would touch every election-safety proof. The case is put outside the gate (K row 42; the same at a user's
  `refresh_server_state` before the first election, K row 45). It is not a defect:
  only one node initializes (K2), so the term-0 ballot has one leader, and every other node's vote is below it.

## 8. Progress

- **O4-1 (2026-10-07).** `src/ports/openraft/coupling/` (port-own): `rank.rs` (`rank`/`unrank`/`idx_view`, `enc`,
  `lemma_enc_order`, `lemma_idx_view_range`), `gstate.rs` (`GhostState`, the ghost operations `open_recv`,
  `open_tick`, `ghost_set`, `ghost_send`, `close_seg` as `RaftState` methods over `log_ok` = `log_inv ∧ wf ∧
  routed`, each with the `log_frame` frame), `view.rs` (`LogIdList::{last_index_view, holds_index, key_pos,
  leader_at}` = `at_spec`, `α` = `state_view`, `log_ids_agree`, `Engine::{universe_ok, alpha, coupled, inv}`,
  `lemma_wf_ghost_only`, `ghost_init`). The seed's `O4` table adds `RaftState::gs`. The diff-2 lint takes
  `--port openraft` (base `0de40df5`): 0 unregistered changes. The test crate mounts `protocol::RaftOR` (the
  coupling names it); the unit tests are unchanged (409 run, 402 pass, the 7 expected failures). 742 verified
  (724 + 18), 0 errors, 0 auto-chosen triggers, pinned and rolling.
- **O4-2, first part: the campaign (2026-10-07).** `elect`, `elect_by_leadership_transfer`, `do_elect` and `pre_elect`
  require and ensure `inv`. `do_elect` closes two segments with the coupling module's segment-level recording helpers
  (`gstate.rs`): `ghost_flush_all` (LFlush to the whole log, when not durable yet) and `ghost_campaign` (LTimeout at
  `enc(T + 1, self)`, one `Send` of the `RequestVote`). The guards and the coupling after the step are
  `coupling/vote.rs` (`lemma_campaign_guards`, `lemma_campaign_coupled`). Pre-Vote changes nothing in the view,
  so `pre_elect` keeps `inv` without recording. Decisions taken on the way:
  - **Durability at a campaign (K row 28).** LTimeout requires a durable log; `do_elect` does not wait for a flush.
    openraft's storage contract does: every write IO is serialized (`RaftLogStorage`, "saving a vote and appending
    a log entry must be serialized too"), `save_vote` persists before it returns, and the core runs `SendVote` after
    `SaveVote` (`run_command`; K11). So the request leaves with a durable log; the ghost log closes the LFlush right
    before the LTimeout. A crash between the two is O4-6's (the certificate is behind both).
  - **More ghost fields.** `durable_len` and `accepted` are ghost (`durable_g`, `accepted_g`), like the per-role
    records: the spec sets them at steps (`durable_len` with a non-leader's log change, `accepted` to 0 on a new
    term), while the code's cursors move with the IO. Their ties to the code (`log_progress.flushed`,
    `log_progress.accepted`) are added where a step needs them (O4-4, O4-6).
  - **`inv` gains** `gate_log` (no shadow entry carries a membership change; `durable_g` within the shadow log), the
    vote's node in the universe, and `wire_ok` (E1, below).
  - **E1 on the output queue.** `wire_ok`: every message command in `output.commands` has its spec message recorded
    as a `Send` in the ghost log (`cmd_ok`, `recorded`). The message commands grow step by step (`is_msg_cmd`: now
    `SendVote`, viewed by `vote_req_view`); a log id at index 0 views as the empty log (term 0). `EngineOutput`'s
    `push_command`/`prepend_command`/`pop_command` gained their queue contracts, and `From<sm::Command> for Command`
    its specification (O2 had deferred it), so a state-machine command is provably not a message.
  - **[O10-10, 2026-10-26] E1 for the follower's reply (IOMatch per step).** The AppendEntries reply is a `Respond`
    command whose value the host sends once the io flushed (`when: IOFlushed`); the command carries no request, so
    its binding is a per-step postcondition, not a clause of `wire_ok`: `Engine::handle_append_entries` ensures
    that the `Respond` it queued holds a value `r` with `recorded(glog, ae_reply_view(u, me, vote, r))`, where
    `ae_reply_view` (view.rs) reads a success `Ok(lid)` as the spec's `AppendResponse` with `match_index =
    lid.index` (the leader infers the match from the last log id; `LogSegment::last` is the last entry's id or the
    request's prev), a conflict as a failure at the request's term and a higher vote as a failure at this node's
    term. `append_entries` ensures the same of its own result (`stream_of` maps the refusal to the stream's error);
    the three recording operations (`ghost_ae_low_vote`, `ghost_ae_conflict`, `ghost_ae_accept`) ensure the
    recorded reply (`reject_resp`, the last component's `fae_resp`), carried from `lemma_fae_seg` /
    `lemma_comps_log` / `ghost_accept_comps`; `VoteHandler::update_vote`'s refusal names this node's vote and
    `ensure_log_consecutive`'s is a conflict (two contract clauses). [O10-13 T7, 2026-10-27] The per-step
    postcondition became an invariant clause: `resp_ok` binds every `Respond` in the queue and every reply in
    `pending_responds.on_log_io` under its condition (`resp_bound`), `out_frame` covers replies and the pending
    queue, the three reply-queuing functions ensure `out_frame_but_last` with the last reply bound, and the host's
    queue code (`postpone_command`, `pop_if_satisfied`) has the contracts `theorem_respond_release` needs. The vote reply was bound already
    (`handle_vote_req` ensures `vote_resp_view` recorded); the snapshot reply (`SnapshotResponse { vote }`) and the
    leader's streams (K5) stay as they were. Three port rewrites made the values specifiable (port-audit §14).
  - **Frames, by a seed pass.** Every exec function that can change a `RaftState` (a `&mut RaftState` parameter, or
    `&mut self` in an inherent impl of `RaftState` or `Engine`) ensures `gs == old(gs)`, and every one that can change
    an `EngineOutput` ensures `out_frame` (no new message command); loops in them carry both as invariants. The
    functions that record are excluded by name (`GS_SKIP`), as are the getters that return a handler handle (a
    returned borrow carries no contract). `scripts/port_openraft_o4.py` `gs_frames`; 71 frame clauses.
  - 749 verified, 0 errors, 0 auto-chosen triggers, pinned and rolling; the unit tests unchanged; the diff-2 lint 0
    (its ghost-call pattern now accepts `self.state.ghost_*`).

- **O4-2, second part: the vote request (2026-10-07).** `handle_vote_req` requires and ensures `inv`, takes K row 29
  (a well-formed request), and ensures E1 for its reply (`vote_resp_view`: the voter is the responder, since openraft's
  reply names no sender). Every return records through `Engine::ghost_vote_req` (`coupling/vote.rs`): a refusal (the
  leader lease, the quorum-ack lease, a shorter log, a lower vote) is `LRejectVote`; a grant is `LGrantVote`, after an
  `LStepDown` to the request's term when that term is higher (raft-rs's two-step refinement; the request is received
  again for the grant). The proof uses:
  - `lemma_log_id_ge`: the code's log-id order (`req.last_log_id >= my last_log_id`) is the spec's up-to-date order
    (`candidate_log_ok`) on well-formed log ids (`log_id_wf`: index 0 exactly at term 0, the leader in the universe);
  - the grant record (`grant_ok` in `inv`: `voted_g ⇒ voted_for_g = rank(vote's node)`): at an equal spec term the
    request's leader id is the vote's (`enc` is injective above term 0), so the spec's "voted for nobody else" holds;
  - `inv` also gains: every shadow entry's term is at least 1, and the last log id is well formed.
  The vote-handler chain (`update_vote` → `update_internal_server_state` → `become_following`) now states that a
  following node has no candidate and no pre-candidate, and `VoteResponse::new` its fields.
- **One closed segment at once (`coupling/segment.rs`).** Where a step's recording depends on a ghost condition (a
  step down only when the term is higher), the code cannot branch on it: `RaftState::record_segment_if` appends a
  whole segment (opener, writes, sends, close) or nothing, as one ghost assignment. `lemma_segment` proves it once,
  by induction over the writes and the sends, from the spec's per-entry segment lemmas; a literal write list unfolds
  by `lemma_apply_sets_seq`. Later steps reuse it.
- 771 verified, 0 errors, 0 auto-chosen triggers, pinned and rolling; unit tests unchanged; diff-2 lint 0.

- **O4-2, third part: the vote response and the leader's establishment (2026-10-07).** The election path is
  coupled end to end: `handle_vote_resp` and `establish_leader` require and ensure `inv` (K row 32: a well-formed
  vote response).
  - A grant for the current candidacy is `LReceiveVoteGranted` (`ghost_vote_granted`); a refusal carrying a greater
    vote is `LStepDown` to its term (`ghost_vote_resp_reject`; the code discards `update_vote`'s result, so the
    helper reads the outcome off the vote order); an equal or lower vote changes nothing in the view.
  - On a quorum, `establish_leader` records `LBecomeLeader` (`ghost_become_leader`) once the candidate has become
    the leader, then the blank entry as `LClientRequest` after `leader_append_entries`. In between the leader's vote
    is not committed yet, so `inv` is split as `wf ∧ inv_g` and the helper restores `inv_g` only.
  - Two facts are boundary rows until their proofs (§10): the tally is a quorum of the voters (row 30, `grant_by`'s
    answer: `VecProgress`'s sorted-prefix quorum logic, the commit rule needs the same proof, so it becomes its own
    step O4-Q), and the winner holds a log (row 31: its membership came from one).
  - `inv` gains `roles_ok`: a leader's or candidate's ballot is above term 0, and a leader's log is non-empty.
- **The leader's appends.** `leader_append_entries` stays frame-only (no recording inside: `become_leader` also calls
  it, on leader restore, which O4-6 records with startup's `LRestart`). It now states what it appended: every held
  index keeps its leader (`keeps_leaders`), and the batch's indices are the leader's (`new_range_at`). The callers
  record: `RaftState::record_client_requests` appends one closed `Tick, Set(log), Set(accepted),
  Close(ClientRequest)` segment per entry and grows the shadow log (`coupling/leader.rs`, `lemma_client_requests`
  by induction over the batch). An entry's spec value is `payload_value(payload)`, uninterpreted; `RaftPayload`
  gained `blank_spec` so a blank entry's value can be named.
- **"The leader at an index" is now a scan from the end** (`leader_in`: the last key whose predecessor lies below
  the index), so a push of a key, or a same-leader replacement of the last key, leaves the earlier indices' leaders
  as they were by unfolding. `append` and `push_key_log_id` state exactly which of the two they did.
- **Two Verus lessons.** (1) A quantified fact proved inside one branch of an `if` does not survive the merge of
  the branches; state non-quantified facts in the branch (here: the two appends are one append of `last`) and
  derive the quantified one after the merge. (2) A quantified postcondition that its own body asserts verbatim may
  still fail; a named predicate (`new_range_at`, `keeps_leaders`) in both places verifies. Likewise a whole-struct
  equality of two `LState`s sometimes needs its fields asserted one by one.
- 788 verified, 0 errors, 0 auto-chosen triggers, pinned and rolling; unit tests unchanged; diff-2 lint 0 (it now
  accepts `record_*` ghost calls and a trait declaration's named return).

- **O4-2, last part: Pre-Vote (2026-10-07). O4-2 is complete.** Pre-Vote changes nothing in the view (S1), but its
  reply carries the responder's vote, which the requester adopts when it is greater; the requester's `LStepDown` then
  needs a received message that was sent. So `handle_pre_vote_req` records its reply as the spec's commit share at
  0/0 (`LShareCommit`, `ghost_share`; E1: `prevote_resp_view`), and `handle_pre_vote_resp` records `LStepDown` when it
  adopts a greater vote (`ghost_adopt_vote`, any role: a follower's term-0 vote may be replaced by another term-0
  ballot, which the view does not see). A granted Pre-Vote leaves the view as it is, so `inv` holds at the election
  it may start: pending row 1 is gone. The grant record now also says a vote was granted only above term 0, and K
  row 32 bounds a vote naming this node by this node's own vote with the committed flag (the true property: only
  this node makes and commits such votes), which is what shows that a strictly greater reply names another node.
  790 verified, 0 errors, 0 auto-chosen triggers, pinned and rolling; unit tests unchanged; diff-2 lint 0.

- **O4-Q, first part: the quorum test and `update_at` (2026-10-07).** The quorum set's test is specified:
  `QuorumSet::is_quorum_spec` (a majority of a voter set; a joint set: a majority of every config) with
  `lemma_quorum_monotone` (a superset of a quorum is a quorum), proved for every impl. The three counting bodies
  (`BTreeSet`, `Vec<BTreeSet>`, `Membership`) are trusted against it (`external_body`: they count over a cloned
  generic iterator, which Verus cannot specify; the contract reads the iterator's elements through
  `IteratorSpec::remaining`). `VecProgress`'s invariant (`coupling/quorum.rs`): the voters above `quorum_accepted`
  form a descending prefix, and the voters at or above it form a quorum (or it is the bottom of the order).
  `move_up` states the rotation it performs and what it passed (its reversed loop is named, `for i in it: ..`, so the
  moving entry's position is known); `update_at` keeps the invariant under the condition that it held with the
  updated entry read at its previous progress (and the progress order is a total order: `total_order`, proved for
  bool, `Option<LogId>` and `Option<Instant>`), its scan setting a new value only for a prefix the quorum set
  accepts. This is where openraft #1802 was (a skipped `move_up`). The `Arc` delegation of `is_quorum` reads `**self`
  for `as_ref()` (an equivalent rewrite, T3: Verus has no specification of `Arc::as_ref`). 802 verified, pinned and
  rolling. Open: construction (`new_from`, which needs the sort's specification), the reset path, threading the
  invariant through the candidate's and the leader's `wf`, and the candidate's tally (boundary row 30).

- **O4-Q, second part: construction (2026-10-07).** `new_from` (every `VecProgress` is built by it) establishes the
  invariant: the voters are sorted descending, and the scan takes the first prefix the quorum set accepts, or keeps
  the default value, which is the bottom of the order (`default_bottom`: bool's `false`, `Option`'s `None`). The sort
  is routed to a specialized glue function, `sort_progress_desc` (T6: the original's `sort_by` with its closure,
  inside the trusted glue, stated as a permutation in descending order of `cmp`; a general comparator contract does
  not let Verus read the closure's result). `cmp_agrees` (`cmp` is `partial_cmp`) joins the order laws; bool's is
  trusted like bool's order (vstd has no `Ord` specification for bool and the orphan rule forbids one). The result
  is named for its proof (T3). 806 verified, pinned and rolling.

- **O4-Q, third part: the candidate's tally is the spec's majority (2026-10-07).** The candidate's `wf` now carries
  `VecProgress`'s invariant; `Candidate::new` states that a new tally grants nobody (`lemma_fresh_tally_empty`: the
  entries `new_from` builds all hold the default value, `false`), and `grant_by` that the granted voters gain at most
  `target` and that a `true` answer is the tally's quorum value. `inv` gains `tally_ok`: every voter the candidate's
  progress marks granted is in the universe and its rank is in `votes_granted`, and so is the candidate's own rank.
  The campaign establishes it (an empty tally; the candidate's own vote is in `votes_granted` from `LTimeout`), and a
  grant keeps it (`ghost_vote_granted`; the candidate's own grant, which arrives as a `VoteResponse` from itself, is a
  stutter). `establish_leader` now requires the tally's quorum value to be `true` (its only caller has just seen
  `grant_by` answer `true`), and `lemma_tally_quorum` derives the spec's `election_quorum_ok`: the granted voters
  form a quorum of every config of the candidate's membership, one of those configs is the universe, and their
  ranks (as many as the voters, `lemma_idx_view_len`) are granted server indices. Boundary row 30 shrinks to the
  static-voters gate (§10). No place where the code fails to refine the spec turned up. 815 verified, 0 errors, 0
  auto-chosen triggers, pinned and rolling; unit tests unchanged; diff-2 lint 0. Open in O4-Q: the leader's `wf`
  does not carry the invariant yet; it is threaded with the commit rule in O4-3.

- **O4-3, first part: client writes and the streams' sends (2026-10-07).** The design of the sends is §2.7 (written
  first, after reading the host's replication stream and heartbeat worker). The client write is an entry point of the
  carrier: `write_entries` (and `change_membership`/`append_membership`, which reach it with the Engine unchanged)
  `requires inv` and `ensures inv`; after `leader_append_entries` it records one `LClientRequest` per payload
  (`record_client_requests`, the batch's spec entries `batch_entries`). Its `?` on `leader_append_entries` is
  written out as a `match` so that the early return carries its proof (T3). The eager sends are
  `RaftState::ghost_send_all` (`coupling/sends.rs`): per follower, `2|log| + 1` closed `LSendAppendEntries`
  segments (the heartbeats at `0..=|log|`, the entries at `0..|log|`), each with its `Set(SentLen)`, proved by
  induction over the jobs and the followers (`lemma_flog`, `lemma_alog`, `lemma_send_all`). `inv` gains
  `sends_ok` (`inv_g = inv_g0 ∧ sends_ok`): while leading, every such message of the current state is sent to
  every follower. `LBecomeLeader` (which resets the sent prefix), the blank entry and every client batch end with
  the sends; every other recorded step keeps the leader's term, log and commit or ends the leadership
  (`lemma_sends_frame`). `lemma_append_coupled` (a batch of `k` entries, with the sends) replaces the blank entry's
  one-entry lemma. `assign_log_ids`/`leader_append_entries` now state that an appended batch is non-empty. The
  diff-2 lint accepts ghost calls through the carrier's `self.engine`. No place where the code fails to refine the
  spec turned up in the code proved here; the host side has the candidate F-O1 and the benign commit lag (§2.7).
  824 verified, 0 errors, 0 auto-chosen triggers, pinned and rolling; unit tests unchanged; diff-2 lint 0.

- **O4-3, second part (first piece): the leader's progress carries the quorum invariant (2026-10-07).**
  `Leader::wf` now includes `progress.inv()` (O4-Q's `VecProgress` invariant over `Option<LogId>` values;
  `lemma_vp_facts_log_id` gives the order facts). `Leader::new` establishes it through `VecProgress::new`;
  `upgrade_quorum_set` (membership rebuilds) states it as `new_from` does; the replication streams' loops
  (`rebuild_replication_streams`, `initiate_replication`) change only the entries' inflight state, which the
  invariant does not read (`lemma_inv_values`; `next_send` now states that it keeps the entry's id and matching).
  826 verified, 0 errors, 0 auto-chosen triggers, pinned and rolling; unit tests unchanged; diff-2 lint 0. Next:
  V2 (the leader's matching ids against `match_index`), the static-voters clause, and the commit rule.

- **O4-3, second part (second piece): the static voters and V2 (2026-10-07).** `inv` gains two clauses.
  `static_ok`: the candidate's and the leader's quorum sets have a configuration that is the universe (the
  candidate's two copies of its quorum set are the same). Boundary row 30 moves from `establish_leader` to
  `new_candidate`, where the quorum set is copied from the effective membership: the gate is trusted once, at its
  source, and carried by the invariant (`Candidate::new`, `into_leader`, `Leader::new` and `establish` state that the
  quorum set is passed through; `Arc::clone` is given its trusted std specification, a new handle to the same value).
  Boundary row 33 (new, a gate row): a client batch holds no membership entry, so `leader_append_entries` never
  rebuilds the progress (`change_membership`/`append_membership` are outside the static gate). `leader_ok` (V2):
  for every voter of the leader's progress, its matching id is a log id of the leader's log (`lid_in`: within the
  last index, the leader of its index while held, a leader at most the current vote's); this node's own entry is
  durable that far; another node's `match_index` is at least that far; and the quorum-accepted value is a log id of
  the log. A new leader's voters match nothing (`ProgressEntry::empty` and the closure in `Leader::new` state it: a
  closure contract, T3), so its accepted value is the bottom (`lemma_fresh_leader_ok`: the universe is no quorum of
  nobody). A batch keeps V2 (`lemma_lid_in_grow`; the streams keep the progress values, `same_values`). The vote
  path's `update_vote` states that the same leader keeps its progress. 829 verified, 0 errors.

- **O4-3, second part (third piece): the commit rule (2026-10-07).** The leader's acknowledgements and commits are
  recorded where the code makes them, in the replication handler (`coupling/commit.rs`). The handlers receive the
  Engine's fields one by one, so their contracts state the invariant of `Engine::of_leader(config, leader, state,
  output)` (no candidate); `lemma_inv_of_leader`/`lemma_inv_from_leader` move between it and the real Engine.
  - `update_matching` records `LHandleAppendResponse` (`ghost_append_resp`: the target's success at the leader's
    term, `ack_msg`) when the updater moved the voter's matching and the spec's `match_index` for it is lower; an
    acknowledgement the spec already counts is a stutter (so V2 needs no uniqueness of the progress ids). The updater
    is a returned `&mut` handle, so what it does is S row 34 (it keeps the id and moves matching up to `log_id`, or
    leaves it; proved since 2026-10-31 through `final` specs on the handle); B row 16 at this site now follows from it, and `update_at`'s precondition is proved
    (`lemma_inv_with_update`). `update_at` now states that the voters are the old ones reordered (`members_of`) and
    that a new accepted value is a voter's (`qa_of_voter`); `lemma_after_ack` restores the invariant.
  - `try_commit_quorum_accepted` records `LAdvanceCommitIndex` when the local committed id moves
    (`ghost_advance_commit`), then the streams' messages again. **`lemma_commit_guard` is the commit rule:** the value
    a quorum of the progress accepted, of the current vote and above the local committed id, is above the spec's
    commit index, held in the log at the current term, and replicated on a majority of the universe (the voters at or
    above it: this node up to its durable prefix, the others up to their `match_index`; `lemma_ge_index` reads the
    log-id order through `enc`). It needs three new clauses of `inv`: `log_mono` (the shadow log's terms do not
    decrease and stay at most the current term), `commit_in` (the committed id is a log id of the log, the purged
    prefix within it), and a stronger `lid_in` (the leader's node in the universe, index 0 exactly at term 0, an id
    below the purged one has a leader at most the purged one's). `update_local_committed` and `is_same_leader` now
    state their results. B row 12 (the membership half of the commit rule, `commit_ok`) stays a row.
  - `update_local_progress` (this node's own flush) records `LFlush` up to the flushed id (`ghost_flush_to`) before
    it counts itself (`lemma_after_flush`).
  - At the carrier: pending rows 6 (`ReplicationProgress`) and 7 (`LocalIO`), and K rows 34 (a replication progress
    comes from another node of the universe; a success names a log id this leader sent) and 35 (a flushed log io of
    this leader names a log id of its log). The universe's size fits a u64 (K1, `universe_ok`).
  No place where the code fails to refine the spec turned up on this path. 842 verified, 0 errors, 0 auto-chosen
  triggers, pinned and rolling; unit tests unchanged; diff-2 lint 0.

- **O4-4, first part: S6' and the revised eager sends (2026-10-07).** The follower's side (§2.8) needs the
  components of a request to carry a commit the leader recorded with them, which a lagging stream commit breaks.
  S6' (`../spec/openraft-spec.md`) narrows the commit-knowledge rule to configuration entries: an entry without a
  configuration change may carry any committed position, and a follower's append need not commit (the follower
  commits in a separate step). RaftOR re-verifies (530, 0 errors). The leader's eager sends become: per follower,
  the components with commit 0 (empty at `0..=|log|`, entries at `0..|log|`) and the commit heartbeats
  `(0, none, k)` for every committed `k` (`sends_ok`, `fjob`, `njobs`); a plain entry may carry commit 0 because the
  static gate keeps the log free of configuration entries (`plain_log`, from `gate_log`). 843 verified.

- **O4-4, second part: the log ids at an index, and S3' (2026-10-07).** The follower's steps read the log ids at an
  index, which O3 left unspecified. `LogIdList::at_view(i)` states it (the purged id at its index, the leader of the
  key covering `i` within `(purged, last]`, nothing elsewhere); `ref_at` returns it (`lemma_leader_in_search`: with
  the keys ascending, the covering key is the first at or above `i`), `LogStateReader::ref_log_id`/`ref_view` carry it
  through the trait, and `has_log_id` answers "below the commit, or the log id at its index". `LogIdList::truncate`
  keeps the log ids below the cut and leaves none at or above it (`lemma_first_ge`, `lemma_truncate_view`), with
  `wf` kept: the index half of S row 27. The trusted `binary_search_by_index` now states std's contract on a strictly
  ascending list (the index found, or the insertion point). While writing the refusal path a second mismatch with the
  spec turned up, harmless: a node without the initialization entry refuses an append at prev 0, which the spec (no
  index 0) saw as matching; S3' allows the refusal (`../spec/openraft-spec.md`). Not a bug: the leader backs off and
  sends the entry. RaftOR 530 verified (pinned and rolling; two more lemmas at the resource limit's edge isolated).
  Port region 847 verified.

- **O4-4, third part: appends and truncation in `at_view` terms (2026-10-07).** The follower's accept extends the log
  ids by the request's consecutive ids, after a truncation. `LogIdList::append` states what it does at each index
  (`appended_view`: kept up to the old last, the new id's leader up to it, none beyond; `lemma_append_view`), and
  `extend` by consecutive ids (`extended_view`, opaque, built one append at a time by `lemma_extend_iter`; the loop's
  entry is proved explicitly, `lemma_extended_empty`, which took `extend` back under the resource limit).
  `RaftState::extend_log_ids` and `FollowingHandler::truncate_logs` pass these through; `get_log_id` and
  `Option<RefLogId>::to_log_id` state their results (the latter's `Option::map` written as a match, T3), and a
  leader id's clone is the identity (`lemma_clone_clid`). 855 verified.

- **O4-4, fourth part: the follower's recording helpers, first half (2026-10-07).** `coupling/follow.rs`: a request's
  components (`comp_msg`, `first_comp`, entries read by `ent_view`), K row 36 (`ae_req_ok`: a committed vote above term
  0 of another node of the universe, well-formed log ids at most the vote's leader, no membership entry), the vote
  adopted (`ghost_ae_vote`: `LStepDown` when the term rises, else a stutter), a refusal (`RaftState::ghost_reject`, with
  S3's cut as an option) and the refusal of a lower vote (`ghost_ae_low_vote`). `roles_ok` gains "a leader leads its
  own ballot", `gate_log` "the log id at index 0 (the initialization entry) is at term 0" (carried through the leader's
  appends: `extend_from_same_leader` keeps it). `at_view` meets `holds_index`/`leader_at` (`lemma_at_view_holds`) and
  the last id (`lemma_at_view_last`); truncation states the new last index. Not wired into `append_entries` yet.
  860 verified.

- **O4-4, fifth part: the refusal at a conflicting prev, and the accept's effect on the log ids (2026-10-07).**
  `ghost_ae_conflict` records `LRejectAppendEntries` with S3's cut at the prev (the guard: another log id at the
  prev's index has another leader, so another spec term). K row 36 gains K2 (index 0 holds the one initialization
  entry) and B row 37 (what a request says at or below this node's commit is this node's log: the committed prefix is
  in every leader's log), `ids_agree_at`. `log_ids_agree` gains "a held entry's leader is a node of the universe, above
  term 0". The code side of the accept is specified in `at_view` terms: `ensure_log_consecutive` (match or conflict, and
  the cut), `first_conflicting_index` (the first id not present: `present_at`, `first_conflict`),
  `FollowingHandler::append_entries` (`accepted_ids`: kept below the conflicting entry, the request's ids from there,
  none beyond), `do_append_entries` and the follower's `append_membership` (the log ids untouched). The spec side has
  one accepted component (`fae_seg`, `lemma_fae_seg`) and the components' specification (`comps_log`, `log_upto`,
  `comps_ok`); the induction over the components and the wiring into `append_entries` are next. 866 verified.

- **O4-4, sixth part: the accept, and the wiring into `append_entries` (2026-10-07).** The accept is recorded as one
  `LFollowerAppendEntries` per entry in the view, or one entry-less component when there is none
  (`RaftState::ghost_accept_comps`, `lemma_comps_log`: the induction over the components). The spec's cut is the
  code's first conflict (`acc_sc`), and `comps_ok` is read off the code's checks (`Engine::lemma_accept_comps`): the
  prev matched, the entries before the conflict are present (`lemma_present`: below the commit they are this log's by
  B row 37), the conflicting one is not (another leader at its index, so another spec term, above the commit). The
  invariant after it is split in three lemmas (`lemma_acc_agree`, `lemma_acc_mono`, `lemma_acc_commit`; one body
  hit the resource limit, not raised). `Engine::append_entries` now requires `inv` and K row 36 and ensures `inv`;
  its two `?` are written out (T3) so the early returns record the refusals (`ghost_ae_low_vote`,
  `ghost_ae_conflict`), and the accept follows `FollowingHandler::append_entries` (`ghost_ae_accept`).
  `handle_append_entries` ensures `inv` (the reply is no message command); the carrier trusts `inv` at its call
  (pending row 8) and states K row 36 as its contract. Two facts were missing and are added:
  - `gate_log` gains "an unpurged log that holds anything, or has a commit, holds the initialization entry". The
    request's initialization entry can conflict with this node's only when this node holds none (K2), and the spec
    log above index 0 must then be empty, since the code truncates everything from index 0. The rest of the tier
    kept verifying with the clause added (872 then).
  - K row 36 gains "the entries do not go below the prev's leader" (the leader's log ascends; B row 26 orders the
    entries among themselves only). `log_mono` needs it where the kept prefix meets the appended entries.

  The follower handlers' contracts gain what the step needs: `ensure_log_consecutive` keeps `wf` on a refusal,
  `do_append_entries` keeps the log ids' `wf`, `FollowingHandler::append_entries` keeps the log ids' `wf`, the io's
  bound by the vote, and the config. The commit at the carrier (`update_committed`, part (d)) is next. 879 verified.

- **O4-4, seventh part: the accepted io coupled (2026-10-07).** `inv` gains `acc_ok_e`: a leader's accepted prefix is
  its log; another node's accepted io (`log_progress.accepted`) is an io of its current vote (a vote change resets
  it) whose log id is a log id of its log, at the shadow log's term, at the spec's `accepted` (`acc_ok`; 0 when the
  io names no log id). The code's contracts gain what this reads: `accept_log_io` keeps the greater io,
  `update_vote` resets it on a greater vote (for another node's vote, or an uncommitted one),
  `update_internal_server_state` leaves the io alone under an uncommitted vote, `FollowingHandler::append_entries`
  states the io after an accept (`acc_io_after`; its `Option::map` with a closure written as a match, T3). The
  accept's maximum is taken in log-id order by the code and in index order by the spec; they agree because the two
  ids lie in one ascending log (`lemma_lid_gt`, `lemma_lid_here_le`): the request's ids at or below the accepted
  one are this log's, above it of a leader at least its (B row 38, below). A refusal's cut lies above the accepted
  id for the same reason (`lemma_conflict_acc`). At term 0 every ballot has spec term 0, so a reply's greater
  term-0 ballot resets the io without a step-down; nothing but the initialization entry is accepted at term 0, so
  the spec's `accepted` is already 0.

  B row 37 was too strong and is restated: it said that a request's id at or below the commit is named by the log
  ids, which is false below the purged id (the log ids name nothing there, and a request with no prev from a
  leader whose search reached the start carries such ids). It now says the shadow log's term at the index is the
  id's leader's, and the log ids name it where they hold the index (`id_here`); that is all the accept used.
  886 verified.

- **O4-4, eighth part: the follower's commit, groundwork (2026-10-08).** The code side of the carrier's commit step
  is specified: `MonotonicIncrease::try_update` keeps the greater value, `do_calculate_local_committed` is
  `local_commit_spec`, `update_committed` states the new cluster commit and local commit (`fcommit.rs`); std's
  `min` gains its documented result (trusted std spec, as `max`). `RaftState::wf` gains `cc_le` (the cluster commit's
  vote is at most the vote: every write is at the current vote, which only grows). `inv` gains `cc_e` (not a leader:
  the cluster commit lies in one log with the accepted id) and `cc_vote_e` (an older cluster commit leaves the
  accepted id at most the commit), the latter owed between `append_entries` and the carrier's commit step
  (`inv_owed`, §2.9). B row 40 is added to K row 36 (a request at a vote at least the cluster commit's lies in one
  log with it; this log holds the cluster commit below a matched prev). K2 gains "no cluster commit" on a fresh
  store (`initialize`, `ghost_init`). The commit step itself is not recorded yet: a leader can take a commit from a
  refused older request, which no spec step allows (`findings.md`), and the spec gains an action for it first.
  889 verified.

- **O4-4, ninth part: the commit at the carrier recorded (2026-10-08).** `ghost_learn_commit` records `LLearnCommit`
  when `update_committed` moves the commit index, and the leader's eager sends again (§2.9). The spec gains S10 (a
  leader may learn an earlier term's commit position; `openraft-spec.md`). The leader's eager sends gain the shares
  of every committed position (`ci_msg`, `share_seg`, `clog`). `inv` gains `cc_lid_le` (the cluster commit's log id
  is of a leader at most its vote's), `lead_cc_e` (a leader's own cluster commit is within its commit) and
  `lead_io_ok` in the leader's accepted clause; `lid_in` gains "index above 0 is at a term above 0"; the accepted
  id at index 0 is held or purged. Code contracts: `leader_append_entries` states its accepted io and keeps the
  cluster commit; the same-leader paths of `update_vote`, `update_internal_server_state` and `become_leader` keep the
  cluster commit and the io; `update_local_committed` and `update_committed` keep the membership when the commit
  does not move. B row 39 is stated at the carrier. `lemma_comps_log` is split (`lemma_comps_step`) for the resource
  limit. Followers' and leaders' commits at the carrier are now refined, from the carrier's entry on (pending row 8). 898
  verified.

- **O4-6, first part: the restart (2026-10-08).** `restart.rs`: K row 41 (`restart_ok`) states the Engine the host
  rebuilds after a crash; `ghost_restart` records `LRestart` with `startup`'s decision (`resumes`). A restart as a
  follower keeps the invariant (`lemma_restart_follower`, `lemma_restart_logs`: the durable prefix of a coupled log
  is coupled). A resume needs the guard's clauses the code does not establish: finding rows 1 and 2 (F-O2,
  `findings.md`), each confirmed necessary by removing it, and pending row 9. `verus_glue::finding_row` marks them.
  **[O10-9, 2026-10-26]** The restart now starts from a certificate (`restart_ok(k, n)`, K row 41 restated): every step ends
  with a `Ready` mark (`marks.rs`), a flush report records `Persisted`, and the host names the certificate it resumes from;
  `lemma_restart_logs` is gone (the coupling of the stored log is a clause against the certificate's log), `lemma_restart_follower`
  and `lemma_restart_leader` take `(k, n)`; `ghost_restart` ensures the new incarnation's `durable_cert` is `k`.
  The resumed leader's `become_leader` (blank entry or not, the streams) is part 2.

- **O4-6, second part: the restored leader (2026-10-08).** `roles_ok` gains a clause: a committed vote naming
  this node above term 0 is a leader's. Pending row 9 is removed; a campaign's vote is uncommitted
  (`lemma_campaign_coupled`). K row 42 is added: the rebuilt membership holds this node, and there is no term-0
  restore (§7 decided). `ghost_restart` ensures `inv_resume` on a resume (`lemma_restart_leader`,
  `lemma_sends_prefix`). `become_leader` and `update_internal_server_state` state the new leader (`fresh_lead`,
  `blank_ext`, `lemma_fresh_kept`; boundary row 30 at `new_leader`). `new_leader` ensures its voters match nothing.
  `startup` requires `inv_resume` or `inv` and ensures `inv`, through `ghost_resume` (the blank entry's
  `LClientRequest` and the eager sends) or `lemma_inv_server_state`. 911 verified.

- **O4-7, first part: the carrier keeps the invariant (2026-10-08).** Every carrier entry point now requires and
  ensures `inv`: `handle_append_entries_request`, `handle_notification`, `handle_local_io`,
  `handle_state_machine_result`, `handle_tick`, `handle_tick_election`, `send_heartbeat`, `process_pending_reads`,
  `fail_pending_reads`, `handle_get_linearizer` (with `write_entries` and the membership writes, which had it).
  Pending rows 2–8 are removed. What the arms needed:
  - *Flushes and the applied id* (`try_flush` of the log, apply and snapshot progress) leave the accepted ids, which
    are all the invariant reads (`lemma_inv_io_flush`).
  - *The leader's own data*: its clocks (`update_clock`, `try_update_leader_clock`: only the clock progress moves),
    its next heartbeat, and the inflight data of a failed RPC are no part of the invariant (`lemma_inv_leader_same`).
    A heartbeat outputs no message command (`lemma_inv_out`; heartbeats are recorded eagerly, §2.7).
  - *`update_progress` ensures the invariant now* (O4-3 had only required it). A conflict keeps the target's
    matching under K8 (S row 43: the updater's `&mut` handle, as S row 34), and a reset that moves nothing changes
    nothing (`reset_at`'s new clause). The handler's leader comes back with `lemma_inv_from_leader`.
  - *Two T3 rewrites*: `send_heartbeat`'s transfer check and `process_pending_reads` read the leader through a shared
    borrow instead of the handler struct. When a struct of `&mut` borrows ends without being passed to a call, Verus
    loses the Engine's fields. The struct is only read in both places, so the behavior is the same. `handle_tick` names
    the leader field instead of `leader_mut` (T3, as O3's accessors).
  - *New pending rows*: 10 (`HigherVote`: a leader adopts the higher vote of a refusal; part 2), 11 (the purge at
    the end of `update_progress`) and 12 (a built snapshot's purge); 11 and 12 are O4-5's.
  915 verified.

- **O4-7, second part: a leader adopts a refusal's higher vote (2026-10-08).** A replication stream whose request
  was refused reports the target's vote (`HigherVote`); the carrier adopts it with `update_vote` when the report is
  from this leader's stream. The target recorded the refusal as `reject_resp`: an `AppendResponse` at its vote's
  term. `ghost_higher_vote` records `LStepDown` on that response (`higher_msg`). K row 44 (`higher_vote_ok`) states
  the report: from another node of the universe, its vote greater than this leader's and naming another node. Only
  this node makes votes naming itself, and its vote is this leader's, so the second half holds of any real run.
  With it `update_vote` always adopts, the term grows, and the node becomes a follower. `does_vote_match` states that
  a match needs a vote in the role. Pending row 10 is removed. 916 verified.

- **O4-7, third part: `refresh_server_state` and `trigger_transfer_leader` (2026-10-08).** Both require and ensure
  `inv` and are stutters. `trigger_transfer_leader` marks the transfer target, disables the vote's lease and outputs
  `BroadcastTransferLeader`, a zero-component message (S1); `transfer_leader` and `mark_transfer` state this.
  `refresh_server_state` (a user trigger) re-runs `update_internal_server_state`: the same leader keeps its progress,
  a candidate is kept, and a follower had no role to drop. Two premises are K row 45: the node is a member (static
  voters; otherwise a leader dropped from the membership steps down with no spec step), and the vote is not
  `initialize`'s term-0 committed vote (otherwise the node becomes the term-0 ballot's leader, as at a restore, §7).
  `update_internal_server_state` states that it drops or keeps each role, and that its following path drops every
  role and keeps the log ids and the io. `lemma_inv_frame_misc` collects what the invariant does not read. 917
  verified.

- **O4-5, first part: the snapshot and the purge target in the invariant (2026-10-08).** `snap_in` joins
  `inv_g1`: the snapshot's last log id and `purge_upto` are each at most the local commit and either this log's id
  at their index or at most the purged index (`low_in`; vote-independent, so a vote change keeps it). Every function
  that changes a `RaftState` now also states that it keeps `snapshot_meta` and `purge_upto`, the same automatic
  frame as the ghost state's, except the seven functions that write them (`SNAP_SKIP` in the seed table). Where the
  log changes, `lemma_snap_keep` carries the clause: the leader's append keeps every held id, the follower's accept
  keeps the ids up to the cut, which lies above the commit (`lemma_acc_snap`; when the initialization entry
  conflicts, the log held nothing and there is no snapshot). K row 41 states the rebuilt snapshot and purge target
  (within the new commit, ids of the crashed log); `ghost_init` requires neither on a fresh node. `LogIdList::purge`
  now states its effect on the view (`lemma_purge_view`: the ids at and above the target stay, those below are gone).
  920 verified.

- **O4-5, second part: the purge and the snapshot's purge target (2026-10-08).** `coupling/purge.rs`: the purge is
  a view, the log ids drop a committed prefix that the shadow log keeps. `lemma_inv_purge` shows a purge to the
  purge target keeps the invariant: every log id of the log stays one (`lemma_lid_in_purge`; below the target a
  leader is at most the target's, since the shadow log's terms do not decrease, `lemma_leader_below`), the held ids
  above the target are unchanged, and the target is at most the commit (`snap_in`). The effect is stated down the
  chain (`purged_by`): `LogIdList::purge` (a target at or below the purged id changes nothing), `RaftState::purge_log`,
  `LogHandler::purge_log` and the leader's `ReplicationHandler::try_purge_log`. `Engine::try_purge_log`,
  `trigger_purge_log` and `on_building_snapshot_done` require and ensure `inv`: `calc_purge_upto` returns a held id
  within the snapshot, so `schedule_policy_based_purge` keeps `snap_in`; `trigger_purge_log`'s target is the log's
  id at an index within the snapshot (`get_log_id`); a built snapshot's last log id is a committed id of the log
  (K row 46). `lemma_inv_snap_change` covers a new snapshot, purge target or io flag. `update_matching` and
  `try_commit_quorum_accepted` state that the log ids stay. Pending rows 11 and 12 are removed; no pending row is
  left. 924 verified.

- **O4-5, third part (first step): the install's code contracts (2026-10-08).** Before the install is coupled, its
  effect is stated. `install_full_snapshot` ensures: declined, nothing changes; installed, the snapshot's metadata,
  the purge target and the local commit are the snapshot's last id `x`, the cluster commit stays, the accepted io is
  the greater of the old one and the leader's at `x`, and (`install_ids`) the log ids are purged up to `x` where the
  log held it, else only `x` remains. The purge's premises are proved: the purged id lies below `x` (it is at most
  the commit, which `x` passes; `lemma_purged_below_snap`), so `purge_log` purges (a held target above the purged id,
  or a target past the last id after the conflict's truncation; `LogIdList::purge` and `LogHandler::purge_log` state
  both). `membership_install_snapshot` keeps the vote, the log ids and the io; the install requires the leader's vote
  to be the (committed) vote. New trusted std spec: a derived `Clone` of snapshot metadata copies it
  (`lemma_clone_snap_meta`). Spec: S11 (`../spec/openraft-spec.md`): a stale snapshot is refused with the
  receiver's term. 925 verified.

- **O4-5, third part (second step): the install and the snapshot sends (2026-10-08).** `coupling/snap.rs`: a request
  reads as the `Snapshot` message `snap_msg` (term the vote's, index and term the last id's, content
  `snap_prefix`, the sender's log prefix: K row 47, `snap_req_ok`). `handle_install_full_snapshot` requires and
  ensures `inv`: a lower vote is S11's refusal (`ghost_snap_stale`, after `accept_vote` now states its outcome); a
  higher one steps down first (`ghost_ae_vote`, which takes a `Snapshot` too); then `ghost_snap_install` records
  `LInstallSnapshot` at this node's term in its three outcomes (`snap_sets`, `snap_post`): declined within the
  commit, the log holding the snapshot's id (commit, accepted and durable prefixes move to it, the log ids are
  purged to it), or not (the shadow log becomes the content, only the snapshot's id remains). The reply claims the
  snapshot's position (S5). `lemma_snap_step` is the action, `lemma_snap_post` the invariant; B row 47
  (`snap_agree_ok`) carries the cross-node facts. On the leader side the eager sends now include a snapshot of every
  committed prefix to every follower (`sends_ok`'s fourth clause, `slog`/`sflog`, `LSendSnapshot`), so the message an
  install reads is recorded wherever the sender's commit reached it. The O3 rows of the snapshot paths (1–3, 5–8,
  19, 20: panic-freedom preconditions) stay trusted; 6 and 7 follow from what is now known, the rest want an
  invariant `purged <= purge_upto`. 934 verified.

- **O4-7 reads, step R1: the blank entry and the request (2026-10-08).** The ghost state gains `next_ctx_g`, the
  next fresh read context (`ctx_ok`: every pending and served context lies below it). The invariant gains the
  leader's blank entry (`noop_e` in `inv_g1`, `noop_in` in `inv`, §2.11). The port states where the blank entry is:
  `by_last_leader` (the last leader's run starts at an index the log holds at that leader), `Leader::new`,
  `into_leader`, `establish`, `new_leader` (`noop_new`: the log's id at its index, or past the last id), and
  `become_leader` (no blank appended: the blank entry is held). `coupling/read.rs`: `lemma_noop_new` (held at the
  current term, or the next index), `lemma_committed_above_noop` (proves the read path's O3 boundary row, now gone
  from `handle_get_linearizer`'s `requires`), `lemma_read_index` (`read_lid` = `get_read_log_id`'s result names a
  read index S7 accepts) and `ghost_read_request` (`LReadRequest`, local, the counter as its context).
  `handle_get_linearizer` records the request on the single-voter path (its answer comes with R4) and at the queue
  push; the lease path is K row 48. Leader frames that keep the blank entry: `update_clock`, `update_matching`,
  `update_conflicting`, `transfer_leader`, the same-leader cases of `update_vote`, `update_internal_server_state`,
  `become_leader`. 940 verified.

- **O4-7 reads, step R2: the probes and the echo (2026-10-08).** `coupling/sends.rs`: `ae_msg`, `ae_label`,
  `send_seg`, `flog`, `alog` take the read context; `xlog` runs every follower's messages once per context the
  eager sends go through (`pctxs`: none, then each pending read's); `sends_ok`'s two AppendEntries clauses hold for
  every `probe_ctx`; the frame lemmas share `lemma_ae_sent_frame` and require no new context (`same_msgs`).
  `ghost_read_request` runs the eager sends after recording the read. `coupling/read.rs`: `ghost_ae_echo`
  (`LFollowerHeartbeat` on `echo_msg`, the request's heartbeat component with its context), called at the end of
  the carrier's `handle_append_entries_request`, which takes the context as a ghost argument (K row 36).
  `lemma_accept_comps` is a spinoff (the rolling release's resource limit, after `sends_ok` grew a quantifier).
  947 verified.

- **O4-7 reads, step R3: the acknowledgements and the read clock (2026-10-08).** Ghost state: `rkeys_g`, each
  context's key. `ctx_ok` gains the leader's own acknowledgement, the key and ascending contexts; `clock_ok` (in
  `inv_g1`) is the clock clause (§2.11). Port contracts: `VecProgress::increase_to` (the voters at least `q` gain at
  most the increased id, at most up to the new value; `lemma_set_progress_at`), `Leader::update_clock`,
  `try_update_leader_clock` (also keeps the transfer target), `Leader::new` and `new_leader` (a new clock: only the
  leader's own entry; `lemma_clock_none`), and the clock kept by every leader frame that keeps the blank entry, but
  `rebuild_progresses` and `append_membership` (membership changes, outside the gate). `ghost_read_ack` records
  `LReadRecvAck` at the carrier's `HeartbeatProgress` (K row 49); `ghost_read_request` takes the key (K row 48, now a
  formula: `Engine::k48`). 954 verified.

- **O4-7 reads, step R4: the answers (2026-10-08).** The clock vector's quorum invariant joins `Leader::wf`
  (`increase_to` keeps it, via `lemma_set_progress` and the existing `lemma_inv_frame`; `Leader::new` and
  `rebuild_progresses` establish it from `lemma_vp_facts_instant`). New trusted std spec: `HostInstant`'s equality is
  structural (it derives `PartialEq` over `std::time::Instant`). `static_ok` gains "the clock's quorum set is the
  progress vector's" (`Leader::new`, `into_leader`, `establish`, `new_leader` state it; `increase_to` and the clock
  updates keep the quorum set). `ctx_ok` gains local reads and non-descending keys (K row 48 now also bounds the
  earlier keys). `coupling/read.rs`: `lemma_clock_quorum`, `ghost_read_answer` (`LReadAnswer`, retiring the
  answered contexts), `lemma_self_quorum`. The carrier records the answers after `drain_satisfied` (K row 50) and on
  the single-voter path (B row 51). 961 verified. The read path is coupled end to end: request, probes, echoes,
  acknowledgements, answers.

- **O3 snapshot rows 6 and 7 proved (2026-10-08).** Row 6 (the snapshot's log io is at least the accepted io)
  follows from `RaftState::wf`, the leader's vote being the vote. Row 7 (the snapshot is at least the apply and
  snapshot cursors) follows from the install's own check (the snapshot is above the commit) and the entry's cursor
  row. That entry row (`snapshot_request_ok`, `install_full_snapshot`'s `requires`) was too strong: it asked for
  "the apply cursor is at most the snapshot" of every request, which a stale snapshot (at or below the commit)
  violates, so the stale paths were verified only for inputs the row admitted. It now asks only that the snapshot
  cursor is at most a snapshot above the commit (B row, conditional); the apply half is proved. Discharging the
  rest wants an invariant "the snapshot cursor is at most the commit", whose frames (`io_state.snapshot`) are not
  stated at about fifteen coupling lemmas yet. 961 verified.

- **`initialize` keeps the invariant (2026-10-08).** It requires and ensures `inv`: the vote moves from a term-0
  ballot to this node's committed term-0 ballot and the log gains the initialization entry at index 0, both outside
  the view (§1), so it is a stutter (`lemma_inv_initialize`). `is_initialized` and `check_initialize` now state the
  vote half of openraft's own check (a fresh node's vote is at term 0); the batch is named for the proof (T3). With
  it every Engine entry point and carrier method requires and ensures `inv` (the two `ensure_*_leader_handler`
  checks leave the Engine unchanged), which is O4's exit (roadmap §4). 962 verified.

- **O5, the composition (2026-10-08).** `src/ports/openraft/compose_bridge.rs` (declared from `ports/mod.rs`, next to
  raft-rs's bridge): `lemma_node_cert`, `theorem_openraft_safety`, `theorem_openraft_read_output` (roadmap O5 row).
  `ghost_read_answer` now ensures each answered read's witness segment (`local_read_seg`, in `coupling/read.rs`),
  from `lemma_segment_bounds` (a closed segment appended to a closed log is its last segment); the witness survives
  any growth (`lemma_local_read_seg_grow`). The link from a witness to the linearizer a client receives is the
  read log id recorded at the request (R1) and K row 50. 974 verified.

- **O4-8, the replication stream's request builder (2026-10-08, §2.12).** `StreamState::next_request` and
  `update_sent` are lifted into `replication/stream_protocol.rs` (carrier `StreamProtocol`; `LIFTS` in
  `scripts/port_openraft_expansions.py`); `replication/event_watcher.rs`, `replication/replication_context.rs` and
  `errors/replication_closed.rs` are seeded into the tier (the context's async notifications and the error's
  constructor are host, `external_body`; the batch histogram is compiled out, T1). The builder is synchronous
  (TO5: each `await` of a host future is a call of the host helper; Verus erasure fails on any verified `async fn`
  in this crate, though a small crate verifies one); the two channel borrows are glue reads (T3). The host helpers
  keep the replication context (their only contract besides K row 53). `next_request` ensures that a request it
  returns carries a commit the leader of its vote published (`coupling/stream.rs`, `stream_commit_ok`). Without a
  further fact the postcondition fails at the end of the body: the commit read gives only that some vote's leader
  published it (K row 52). Finding row 3 states the missing fact at the read; F-O1 is a run that violates it. The
  Engine side of `published` is proved (2026-10-09): `try_commit_quorum_accepted` ensures that a new cluster commit,
  the value `ReplicateCommitted` publishes, is a share recorded at the leader's term (`sends_ok`'s share clause, with
  `lemma_own_commit_index`: the granted id is this leader's and at most the local commit in log-id order, so at most
  it in index). So `published(v, c)` holds only for a recorded share of the leader of `v` (K row 52 adds that the
  channel delivers only what the core sent), and the commit half of K5 is replaced by that channel contract and
  finding row 3. 980 verified.

## 9. Pending rows

`verus_glue::o4_pending(n, inv)`: `inv` trusted at a call from code not instrumented yet into an entry point that
requires it. O4 ends with none.

| Row | Site | Removed when |
|---|---|---|
| ~~1~~ | ~~`Engine::handle_pre_vote_resp`, before `elect`~~ | removed with Pre-Vote (O4-2) |
| ~~2~~ | ~~carrier `handle_tick_election`, before `engine.elect`~~ | removed in O4-7 part 1: the carrier's entry points require `inv` |
| ~~3~~ | ~~carrier `handle_tick_election`, before `engine.pre_elect`~~ | removed in O4-7 part 1: the carrier's entry points require `inv` |
| ~~4~~ | ~~carrier `handle_notification` (`VoteResponse`), before `engine.handle_vote_resp`~~ | removed in O4-7 part 1: the carrier's entry points require `inv` |
| ~~5~~ | ~~carrier `handle_notification` (`PreVoteResponse`), before `engine.handle_pre_vote_resp`~~ | removed in O4-7 part 1: the carrier's entry points require `inv` |
| ~~6~~ | ~~carrier `handle_notification` (`ReplicationProgress`), before `update_progress`~~ | removed in O4-7 part 1: the carrier's entry points require `inv` |
| ~~7~~ | ~~carrier `handle_local_io`, before `update_local_progress`~~ | removed in O4-7 part 1: the carrier's entry points require `inv` |
| ~~8~~ | ~~carrier `handle_append_entries_request`, before `engine.handle_append_entries`~~ | removed in O4-7 part 1: the carrier's entry points require `inv` |
| ~~9~~ | ~~`ghost_restart`, a resume: the crashed incarnation was the leader of its committed vote~~ | removed in O4-6 part 2: a `roles_ok` clause (a committed vote naming this node above term 0 is a leader's); term 0 outside the gate (K row 42) |
| ~~10~~ | ~~carrier `handle_notification` (`HigherVote`), after `update_vote`~~ | removed in O4-7 part 2: `ghost_higher_vote` (`LStepDown` on the refusal's `AppendResponse`; K row 44) |
| ~~11~~ | ~~`update_progress`, after `try_purge_log`~~ | removed in O4-5 part 2: `lemma_inv_purge` |
| ~~12~~ | ~~carrier `handle_state_machine_result` (`BuildSnapshotDone`), after `on_building_snapshot_done`~~ | removed in O4-5 part 2: `on_building_snapshot_done` keeps `inv` (K row 46) |

## 10. Host rows added in O4

| Row | Contract | Where |
|---|---|---|
| K row 28 | a vote request leaves after the vote's IO, which completes after every earlier log IO (`RaftLogStorage`'s serialized write IO, `save_vote` persists before returning, `SendVote` runs after `SaveVote`) | `do_elect`: LFlush before LTimeout |
| K row 29 | a vote request from the network is well formed: an uncommitted vote above term 0, from another node of the universe, its last log id well formed (index 0 exactly at term 0, the leader in the universe) | `handle_vote_req` |
| K row 32 | a vote or Pre-Vote reply is well formed: from a node of the universe (this node included: its own grant arrives as a `VoteResponse` from itself, `run_save_vote`), its vote's node in the universe, a vote naming this node at most this node's own vote (committed flag included) | `handle_vote_resp`, `handle_pre_vote_resp` (trusted at the carrier's notification dispatch, boundary row 32) |
| boundary row 30 | static voters: the effective membership has a configuration that is the universe (narrowed by O4-Q from "the tally is a quorum of the voters"; moved by O4-3 to the copy's source and carried by `static_ok`) | `new_candidate`; discharged by the membership coupling (the effective membership under the static gate is the universe's single config) |
| ~~boundary row 33~~ | ~~static voters: a client batch holds no membership entry (the gate; `change_membership` and `append_membership` are outside it)~~ | `leader_append_entries`; lifted at O8-3d part 3 (§2.13): the batch's membership entry is recorded as `LProposeConfChange` |
| trusted std spec | `Arc::clone` returns a handle to the same value (Verus views an `Arc<T>` as its `T`) | `shims/verus_glue.rs` |
| S row 34 | the progress updater (a returned `&mut` handle Verus cannot follow) keeps the entry's id and moves its matching up to the acknowledged id, or leaves it | `update_matching`; meant to be removed by a T3 rewrite of the updater into a method on the entry, but the call at `replication_handler/mod.rs:302` is still trusted (2026-10-31) **Proved** (2026-10-31, contract audit): the updater is specified with Verus's prophecy operator `final`, so no rewrite is needed (with B rows 11 and 16) |
| K row 34 | a replication progress comes from another node of the universe; a success names a log id this leader sent (the target answered the AppendEntries carrying it, at the leader's term) | carrier `ReplicationProgress` dispatch, `update_progress` |
| K row 35 | a flushed log io of this leader names a log id of its log | carrier `handle_local_io`, `update_local_progress` |
| trusted std spec | `binary_search_by_index` (std's `binary_search_by` on the keys' indices): on a strictly ascending list, `Ok` at the index found, `Err` at the insertion point | `shims/verus_glue.rs`; `LogIdList::{ref_at, truncate, purge}` |
| boundary row 31 | the winner of an election holds a log (its membership came from one) | `establish_leader`; meant to be discharged by a `RaftState` invariant relating the membership's log id to the log ids, but the call at `engine_impl.rs:1234` is still trusted (2026-10-31) **Proved** (2026-12-14, contract audit §9): the invariant already had that relation. A campaigner is a member (`candidate_wf`); a membership with a member has a log id (`mem_ok`); that id is the log's, the purged id's side, or the held initialization entry's (`mem_ids_in`, `zero_held`): `lemma_member_holds_log` |
| K row 36 | an AppendEntries request from the network is well formed: a committed vote above term 0 of another node of the universe; its log ids well formed (index 0 exactly at term 0, the leader in the universe), at most the vote's leader; a membership entry is well formed (one or two non-empty configurations within the universe, K1; and, 2026-12-05, every voter one of its nodes, B row 23) and the initialization entry's membership is the initial configuration (O8-3d; until then: no membership entry, the static gate); the entries not below the prev's leader (the leader's log ascends). K2 (the roadmap's caller contract: exactly one node calls `initialize`): a request's index-0 id is this node's when this node holds one | `Engine::append_entries`, `handle_append_entries`, the carrier's `handle_append_entries_request` |
| B row 37 | what a request says at or below this node's commit is this node's log: the shadow log's term at the index is the id's leader's, and the log ids name it where they hold the index (the committed prefix is in every later leader's log). Restated in O4-4 part 7: the first form required the log ids to name it below the purged id too | with K row 36 (`ids_agree_at`, `id_here`) |
| B row 38 | what a request at the vote of this node's accepted io says at or below the accepted log id is this node's log; above it, its leaders are at least the accepted id's (the accepted prefix agrees with the leader's log, S6's `AcceptedAgrees`; the leader's log ascends) | with K row 36 (`acc_agree_at`) |
| B row 39 | the request's commit is a well-formed log id of a leader at most the request's vote's, lying in one log with this node's accepted log id; at a leader, so does its cluster commit (a committed id is in every later leader's log). F-O1 breaks it | carrier `handle_append_entries_request`, before `update_committed` |
| B row 40 | a request at a vote at least this node's cluster commit's: its log ids lie in one log with the cluster commit's (at its index, the same id; below it, a leader at most its; above it, at least its), and where this node holds the request's prev, this log holds the cluster commit at or below it (a committed id is in every later leader's log; log matching below a common id) | with K row 36 (`cc_agree_at`, `cc_prev_at`, opaque) |
| trusted std spec | `min(a, b)` is `b` when `a > b`, else `a` (std's documented result, as `max`) | `shims/verus_glue.rs`; `do_calculate_local_committed` |
| K row 41 (restated O10-13, 2026-10-26) | the restart: the host hands in the crashed incarnation's ghost log `k0` and the io `io` its store holds flushed (`restart_cert(k0, io)` = the certified log after settling `k0` up to `io`) and the stored log length `n`; every message the crashed incarnation sent is in the certificate (the explicit exclusion of a reply sent at once behind an unflushed append, and of a leader's eager sends before a flush that never came); the certificate's streams' sends and its configuration read as a resume needs; the Engine rebuilt from storage holds the certificate's vote (its term and grant), its log to `n` (`durable_len ≤ n ≤ log.len()`: the port's `log_ids_agree`/`gate_log`/`log_mono`/`commit_in`/`snap_in` against that log), a committed id at most its commit (K13), the accepted io of the vote with no log id, nothing flushed, no cluster commit, no role, nothing queued; the ghost state is read off the certificate's view (`gs_of_view`) | `ghost_restart(k0, io, n)`, called by the host between rebuilding the Engine and `startup`; `restart.rs`, `tickets.rs` |
| ~~K7 (gate)~~ | ~~`enable_leader_restore` is on (the default)~~ | [fix, F-O2, branch `openraft-fix`, 2026-11-02] dropped: with upstream #2236 ported, both settings demote and restart as a follower; restore only decides whether `startup` campaigns |
| K row 42 | the restart: the rebuilt membership has this node as a voter (static voters, as boundary row 30); a resumed vote is not `initialize`'s term-0 ballot (§7) | `ghost_restart` |
| boundary row 30 (second site) | static voters: a new leader's quorum set has a configuration that is the universe (as at `new_candidate`) | `become_leader`, after `new_leader` (startup's restore) |
| trusted std spec | a derived `Clone` of snapshot metadata copies every field (log ids are `Copy`; the stored membership's `Clone` is derived) | `shims/verus_glue.rs` (`lemma_clone_snap_meta`); `install_full_snapshot` |
| K row 47 | a snapshot request is well formed: a committed vote above term 0 of another node; a last log id above index 0, at most the vote's leader; the content (`snap_prefix`) is a log prefix of that length ending at the last id's term, its terms ascending, at least 1 and at most the vote's; its membership (well formed, so, 2026-12-05, every voter one of its nodes, B row 23) is the content's last configuration entry, or the initialization entry's when the content has none (`snap_mem_ok`, O8-3d; until then: no membership entry); and (2026-10-31) the membership's log id is at most the last log id, of term 0 at index 0 (the state machine's applied membership) | `handle_install_full_snapshot` |
| B row 47 | the snapshot lies in one log with this node's ids: at or below the commit, log-id order is index order; above the commit, above this node's snapshot; at the accepted io's vote, at or below its id the log holds the snapshot's id, above it the accepted id's index is at most the snapshot's; the cluster commit has its term in the content (and in the log, where the log holds the snapshot's id) at or below the snapshot, a leader at least the snapshot's above it (`snap_agree_ok`) O8-3d adds: where this log holds the snapshot's id, the content is this log's prefix below it (log matching), and a committed membership entry beyond the snapshot is not below the snapshot's membership id (one log's ids ascend); a snapshot that conflicts lies above the committed membership entry (a committed entry is in the sender's log, as B row 25) | `handle_install_full_snapshot`, after the vote |
| B row 25 | a conflicting entry (one the follower's log holds at another id, or a prev it holds at another id) lies above the committed membership entry: a committed entry is in every later leader's log, with the prefix below it | `ensure_log_consecutive`, `truncate_logs`, the follower's `append_entries`; `MembershipState::truncate`'s B row, read by `lemma_cut_mem` |
| K row 54 (widened 2026-10-31) | the restart: `StorageHelper::get_membership` rebuilds the membership from the last two membership entries of the durable log, so it satisfies `mem_ok` against the durable shadow log (whose memberships are well formed, so, 2026-12-05, every voter one of its nodes, B row 23). The committed one is the effective one when that is applied (`get_membership` finds no membership entry above the applied index and returns the applied membership twice), else the one before it (`restart_mem_ok(commit)`; `get_initial_state` re-applies the log to the commit first). The spec's `LRestart` takes the same value (`restart_conf_committed`, S9 §4f). The first form required the committed one to be the earlier, which excluded every restart after an applied membership change | `ghost_restart` (O8-3b), general at O8-3d |
| K row 46 | a built snapshot holds applied entries: its last log id is at most the commit and this log's id at its index, or at most the purged index; and (2026-10-31) it is not behind the scheduled purge target, since the state machine's applied state never is (upstream #2222 broke this at the pin: a restart accepted a state machine behind the purged logs) (`built_snap_ok`) | carrier `handle_state_machine_result` (`BuildSnapshotDone`); `on_building_snapshot_done` |
| K row 44 | a `HigherVote` is well formed: from another node of the universe, its vote greater than this leader's and naming another node (the target's refusal, `reject_resp`) | carrier `handle_notification` (`HigherVote`) |
| K row 45 | `refresh_server_state`: this node is a member of its membership (static voters), and its vote is not `initialize`'s term-0 committed vote (§7) | `refresh_server_state` |
| S row 43 | with K8 (no log reversion), the conflict updater (a `&mut` handle Verus cannot follow) keeps the entry's id and matching; only the search bounds and inflight data move | `update_conflicting` **Proved** (2026-12-14, contract audit §9): the updater ensures the matching stays when the entry's flag and the configuration's are off. The entry's flag is off by `Leader::wf` (`no_reversion`); the configuration's is K8, now a stated premise: `EngineConfig::no_reversion`, required by `handle_notification` |
| K row 52 | the committed channel: a value a stream reads was sent on it by the core, which sends only the commit of a `ReplicateCommitted` the Engine pushed while leading at some vote (`published(v, c)`); nothing ties `v` to the reading stream's vote | `verus_glue::read_committed`; the lifted `next_request` |
| K row 60 | [fix, F-O1, branch `openraft-fix`] the stream's reads in the fixed order: (a) the core publishes a leader's accepted io before any commit of that leader, and a watch channel only grows, so a commit read *before* the accepted io was published by that io's leader or an earlier leadership of this node; (b) such an earlier commit lies within the leader's current commit, whose shares the eager record carries (`sends_ok`); so the commit is one the accepted io's leader shares (`published`). Replaces K row 52 and finding row 3 at the builder (`fixes.md`) | `verus_glue::read_commit_then_accepted`; the lifted `next_request` |
| K row 53 | the log store: `read_log_entries` returns the requested range's entries in order, from right after `prev`, and keeps the range's `prev`; [O10-14] consecutively (`seg_consecutive`: the `t`-th entry's index is `prev + 1 + t`) | the lifted `next_request`'s host helper |
| K row 34 (restated, O10-15) | a success names a log id this leader sent, so its shadow log holds it at its index, at its term (`ack_ok`: `lid_in(m) && held_prev(m)`; the leader sent it from its log, whose prefix does not change at one vote) | the carrier's `ReplicationProgress` dispatch, `update_progress`, `update_matching` |
| K row 58 | [O10-15] a heartbeat worker sends, for the last event it read, `AppendEntries { vote: its leader's vote, prev_log_id: matching, entries: [], leader_commit: cluster_committed }`, and reads only events its own leadership broadcast (workers are rebuilt per leadership) | `core/heartbeat/mod.rs` `HeartbeatWorkersHandle::broadcast` |
| boundary row 59 | [O10-15] a leader's cluster commit lies within its local commit; proved at the leader's own vote (`lemma_hb_commit_own`), trusted when the cluster commit is of an earlier vote (the leader holds every committed entry: Raft's election restriction) | the lifted `broadcast_heartbeat` |
| K row 57 | [O10-14] a stream's request comes from one state of its leader: once a stream at vote `v` has passed its leader check, some step boundary of this node at `v`, leading, holds the range's `prev` (with its term) and every entry the store returned (its view in the shadow log at its index), and the stream's target is another member (`stream_snapshot`) | `boundary_row(57, ..)` in `next_request`, after the check (stated through the existing row function: a new trusted proof fn in `shims/` shifted the solver on three unrelated modules, `IOId::partial_cmp` and two RaftOR lemmas, which then failed) |
| finding row 3 | F-O1: the commit a stream reads is one the leader of the stream's vote published (`stream_commit_ok`); not a trusted assumption: it stands for the candidate (`findings.md`) | the lifted `next_request`, at the request's construction |
| ~~finding rows 1, 2~~ | ~~F-O2: a restoring leader's sent entries and committed entries are durable~~ | [fix, F-O2, branch `openraft-fix`, 2026-11-02] deleted: upstream #2236 ported, no node resumes as leader (`fixes.md`) |
| K row 36 (O4-7 extension) | the request's ghost read context (the carrier's argument `x`) is 0, or the context of a read pending at the sender, at the request's vote, when it sent the request (so the sender's eager sends recorded the request's heartbeat component with it) | carrier `handle_append_entries_request` |
| K row 48 | reads are ReadIndex (`max_quorum_ack_age == 0`; a lease read, a positive age, is outside the gate) and the clock is monotone: no acknowledgement the leader recorded lies after `now`, so the lease path (`now < acked + age`) is not taken, and a new read's key (`now - 0`) is past no clock entry (a learner's too, `Engine::k48`) | carrier `handle_get_linearizer` (the lease path; the request on the single-voter path and at the queue push) |
| K row 50 | the pending-read queue (host code, `core/linearizable_read`): `drain_satisfied(q)` answers exactly the queued reads keyed below `q`, each with the read log id it was queued with; `drain_expired` and `drain_all_with_error` answer none with success | carrier `process_pending_reads` |
| K row 50b (2026-11-21, from the audit of §2.16) | the code's read queue is a part of the spec's: every read the queue holds is a pending read of the spec, with the same key and read log id. It rests on the executor (host, `raft_core.rs`, not ported): it runs `Command::FailPendingReads` (prepended by `become_following`, the only place the Engine drops its leader) before the next `process_pending_reads`, so the queue is emptied whenever the spec's is; and a restart starts with an empty queue. Stated nowhere before; K row 50 alone does not give "a read the code answers is one the spec answers" | carrier `process_pending_reads`; the executor's command loop |
| B row 51 (restated 2026-10-31) | a single voter (`is_self_quorum`: the clock's one voter is this leader) means the active configuration is this node, and the outgoing one is empty or this node (`self_conf`). The first form, "the universe is this node", was false once a membership change leaves one voter (O8 lifted the static voters); `lemma_self_quorum` now reads the configuration. **Proved** (2026-12-05): `Leader::wf` requires `voters_ok` of the read clock (its voter prefix holds exactly the quorum set's voters), and `lemma_self_conf` derives `self_conf` from `is_self_quorum` with `qs_inv` and `mem_wf` (`contract-audit.md` §9) | carrier `handle_get_linearizer`, the single-voter path |
| trusted std spec | `HostInstant`'s equality is structural (derived `PartialEq` over `std::time::Instant`) | `shims/verus_glue.rs`; the read clock's quorum invariant |
| K row 49 | a `HeartbeatProgress(target, T)` that moves the leader's clock: `target` is another node of the universe and answered, at this leader's vote, the RPC this leader sent at `T`, whose read context was that of the last read queued before `T` (so its echo is the follower's `LFollowerHeartbeat` reply). F-O3 breaks it: a pipelined stream credits an answer with a later request's sending time (`findings.md`). [fix, F-O3, branch `openraft-fix`] The crediting is verified across the stream's calls (`push_queue`, `drain_acked_queue`, `queue_ok`); the row keeps only the transport's one response per request in request order, the task pushing each request when it sends it, calling `drain_acked` once per successful response and forwarding its result, a new queue per stream session with the host's ghost stream, the target and the read context (`fixes.md`) | carrier `handle_notification` (`HeartbeatProgress`), `ghost_read_ack` |
| ~~O3 B row (read path)~~ | ~~a committed id past the leader's blank entry is the leader's own~~ | proved in O4-7 R1 (`lemma_committed_above_noop`); removed from `handle_get_linearizer`'s `requires` |
| B row 55 | the proposed membership is well formed: its nodes are in the universe (K1), each of its configurations is non-empty (`ensure_quorum_defined`), and (2026-12-05, B row 23) every voter is one of its nodes (`ensure_voter_nodes`) | `leader_append_entries`, on the batch's membership payload (O8-3d part 3) |
| B row 56 | the proposed membership's quorums meet the active configuration's (openraft's `next_coherent`/`bridge_to` on `change_membership`'s path, `validate_append_membership` on `append_membership`'s; not stated as a postcondition) | `leader_append_entries` (O8-3d part 3) |
| ~~finding row 4~~ | ~~F-O4: a membership proposed on `change_membership`'s path refines the active configuration's quorums, or an entry of the leader's own term is committed~~ | [fix, F-O4, branch `openraft-fix`, 2026-11-02] deleted: upstream #2194 ported, `change_membership` takes the own-term barrier as `append_membership` does, and `lemma_barrier` proves the clause (`fixes.md`) |
| ~~finding row 5 (was B row 9, 2026-10-31)~~ | ~~`append_membership` is called by a leader in its membership~~ | [fix, #2169, branch `openraft-fix`, 2026-11-02] deleted: upstream #2196 ported, the two assertions are removed (`fixes.md`) |
| (fresh) | `ghost_init`'s preconditions: a fresh node (no role, the vote `(0, self)`, no log, nothing committed or accepted, an empty output queue) | `Engine::ghost_init` |

