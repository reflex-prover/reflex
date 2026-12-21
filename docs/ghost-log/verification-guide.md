# Verifying an Existing Rust System with Ghost Logs

This guide walks through applying ghost-log refinement to an existing Rust system. It is intended for
developers doing the verification themselves or directing an AI agent. The goal is to preserve the
implementation and build a proof that a verifier can check and a developer can audit.

The proof has two parts: **show that the log faithfully explains the implementation's state and effects,
then show that its closed segments form a valid spec execution.** Connect that execution to actual I/O,
host behavior, and the system properties you want to establish.

The steps below use the shared library and case studies in this repository. The
[contract framework](theory/contract-framework.md) explains the design; the code defines the interfaces
available today. In particular, `Exchange`, `Segment`, and `Close` are names for proof responsibilities
in the design, not necessarily functions you can import under those names.

## The shape of a finished case: six obligations

Every case on `main` is being brought to the same shape, and a new case should be built to it from the start.
The six obligations below are what a reviewer checks first; Steps 5 to 8 say how to meet each one, and the
table names the library interface and a case to copy from.

| # | Obligation | What it means | Library | Copy from |
|---|---|---|---|---|
| 1 | **Ghost state is protected** | The log, the I/O records and any other ghost resource change only through an interface whose rule the verifier checks at every change. No code path can assign them | `GLog`, `GHist`, `guarded_resource!` in [ghost_log_handle](../../src/protocol/ghost_log_handle.rs) | [delta-rs `WLog`](../../src/ports/deltars/coupling/writer.rs), [OpenRaft `TlHandle`](../../src/ports/openraft/coupling/tlh.rs) |
| 2 | **IOMatch is complete** | Both halves, as an invariant: every message the code handed out is a `Send` the log records, and every receipt the log names is a message the code was handed. The comparison is against the host's own records, not the log read twice | `GHist` for the two records; `picks` in [ghost_log_exec](../../src/protocol/ghost_log_exec.rs) | [quinn `io_rec`](../../src/ports/quinn/connection/streams/couple.rs), [delta-rs `io_ok`](../../src/ports/deltars/coupling/writer.rs) |
| 3 | **The network is wrapped** | Every place a message leaves goes through a send interface whose precondition is "this message stands in the log as a recorded send". Nothing reaches the wire unrecorded | a `sent_last`-style predicate per case | [quinn's six send interfaces](../../src/ports/quinn/connection/streams/state.rs), [delta-rs `put_opts`](../../src/ports/deltars/shims/object_store.rs) |
| 4 | **Tickets carry permissions** | Where actions interleave and a ticket stands for an unfinished one, the ticket holds the permission of its action, and every record made under it is an event that permission allows | [ghost_log_tickets](../../src/protocol/ghost_log_tickets.rs), [bridge](../../src/protocol/ghost_log_tickets_bridge.rs) | [OpenRaft `tl_ok`](../../src/ports/openraft/coupling/tickets.rs), kept by [`tl_rule_step`](../../src/ports/openraft/coupling/tlh.rs); [Qdrant's event log](../../src/ports/qdrant/host/events.rs) through [ghost_log_tickets_env](../../src/protocol/ghost_log_tickets_env.rs) |
| 5 | **Permission before the first record; every record is the permission's next** | A segment is shown to be one spec action, with its post state, its writes in order and its messages, *before* anything is recorded. Each write and each message recorded must then be the permission's next one, and the close needs only that none is left | `GLog::open_with` / `certify_with`, `set_next`, `send`, `close_done`; `Perm` in [ghost_log_node](../../src/protocol/ghost_log_node.rs) | [delta-rs `wl_segment`](../../src/protocol/Delta/dist_log.rs), [raft-rs `ghost_set` / `close_seg_done`](../../src/ports/raftrs/coupling.rs) |
| 6 | **Composition to the distributed spec** | The nodes' logs, under premises about single calls and single packets only, form a behavior of the distributed spec; the spec's safety theorem then gives the claimed properties | `ComposeProtocol` and `theorem_compose` in [ghost_log_compose](../../src/protocol/ghost_log_compose.rs); `RunProtocol` in [ghost_log_run](../../src/protocol/ghost_log_run.rs); `ExecBridge` and `theorem_exec_run` in [ghost_log_exec](../../src/protocol/ghost_log_exec.rs) | [delta-rs `theorem_exec_delta`](../../src/ports/deltars/coupling/dist_bridge.rs), [quinn `theorem_exec_quinn`](../../src/ports/quinn/connection/streams/exec_bridge.rs) |

The six are not independent. Protection (1) is what makes the send rule (5) hold between the two ends of a
function, not only at its return. The send interface (3) is where IOMatch's send half (2) is established. The
composition (6) reads only what 1 to 5 leave: certified logs and the two I/O records.

A case that has no interleaving actions has no tickets, and point 4 is then a statement to record ("one segment
at a time, each certified whole"), not work to do. delta-rs and quinn are such cases; OpenRaft and Qdrant are
not.

The smallest instance of the composition (obligation 6) is [the relay example](../../src/examples/relay.rs)
(two nodes, one function each); it predates the handles, so read it for the run model only. The most recent
full cases are delta-rs (`docs/ghost-log/delta-rs/roadmap.md` §9.1) and quinn
(`docs/ghost-log/quinn/roadmap.md` §9); each records, point by point, what was built and where.

## 1. Define the verification target

Choose a component with a clear boundary: a Raft protocol core, a DHT's lookup and routing logic, or a
dataflow system's progress tracker. Identify what belongs to the verified component and what remains
the responsibility of the host, storage, and network.

Create `docs/ghost-log/<case>/README.md` and record the following.

| Item | What to record |
|---|---|
| Implementation | Upstream repository, pinned commit, source files, and entry points |
| Goal | The spec and safety properties to establish; whether the work also covers panic freedom, recovery, or other properties |
| Observations | Requests, return values, network messages, application events, and durability guarantees covered by the claim |
| Scope | Configurations, features, error paths, concurrency model, allowed failure points, and exclusions |
| Environment | Contracts for the network, disk, clocks, codecs, dependencies, and host call sequences |
| Versions | This repository's commit, spec revision, Verus version, and matching Rust toolchain |

Express scope restrictions as an explicit gate—a predicate describing supported configurations and
executions—or as entry-point contracts. State who establishes each condition. A runtime check can reject
unsupported input; a ghost precondition must be proved by the caller or declared as an environmental
assumption. A failing proof is not a reason to declare a branch unreachable.

The production case studies organize proofs around nodes or objects. Safe Rust's memory guarantees do
not establish protocol correctness. Shared-memory concurrency also needs contracts for locks or atomics,
access permissions, and invariant preservation. The [contract framework's concurrency sections](theory/contract-framework.md)
and [contract experiments](../../experiments/ghost-log/contract-example/README.md) provide small examples;
they do not establish support for arbitrary safe Rust programs. Liveness likewise needs its own
specification and proof.

Before moving on, you should be able to state the claim in one sentence: **which entry points, at which
revision, satisfy which properties, under which assumptions?** See the
[raft-rs gate](raftrs/gate.md) and [Mako host contract](mako/host-contract.md) for concrete examples.

## 2. Run a small example, then follow a full case study

Start with [ghost_log_toy](../../src/examples/ghost_log_toy/mod.rs). It uses the shared core directly and
covers appends, batching, compaction, durable images, and recovery. Read it in this order:

1. [model.rs](../../src/examples/ghost_log_toy/model.rs): spec states and actions, and the `ToyP: LogProtocol` instance.
2. [image.rs](../../src/examples/ghost_log_toy/image.rs): how the concrete representation relates to the full logical sequence.
3. [server.rs](../../src/examples/ghost_log_toy/server.rs): `couple`, `inv`, recording operations, segment closure, and `certificate`.
4. [path.rs](../../src/examples/ghost_log_toy/path.rs): a verified execution that connects the operations.

Run the following from the repository root, using the latest stable Verus, installed with its Rust
toolchain as the [quick start](../quickstart.md) does:

```bash
VERUS_BIN=/absolute/path/to/verus
"$VERUS_BIN" --version
"$VERUS_BIN" --crate-type=lib --num-threads 4 src/lib.rs \
  --verify-only-module examples::ghost_log_toy::model \
  --verify-only-module examples::ghost_log_toy::image \
  --verify-only-module examples::ghost_log_toy::server \
  --verify-only-module examples::ghost_log_toy::path
```

This checks the four example modules against their dependencies' contracts. The shared library must
also be checked in a full verification run. Report this as a targeted run, not a repository-wide result.
Record the toolchain you use: the versions used by individual experiments may differ from the latest release.

When this guide was first written, the command above was run against code revision `0ac93edb`, using
Verus `0.2026.10.12.4bfc2b4` and Rust toolchain `1.98.1`. It completed with **32 verified, 0 errors** and
exit code 0. This is a reproduction record for that revision.

The toy uses explicit in-memory models of disk and network. It records the spec's acknowledgment when
an append becomes logically complete and transmits it later. For proofs that reorder interleaved
effects, continue with the [batching experiment and its rules](../../experiments/ghost-log/contract-example/README.md).
That experiment has its own framework implementation; its API differs from the shared core.

Use **raft-rs as the main engineering reference**. Read its [port audit](raftrs/port-audit.md), then the
[surface definitions](../../src/ports/raftrs/surface/mod.rs). Follow `Raft::coupled` → `inv_mid` / `inv` →
`lemma_node_cert` through [coupling.rs](../../src/ports/raftrs/coupling.rs) and
[compose_bridge.rs](../../src/ports/raftrs/compose_bridge.rs) to see how the implementation invariant yields
a node certificate.

## 3. Choose the spec and identify what you can reuse

First determine whether you are verifying another implementation of an existing protocol or introducing
a new protocol. That determines the work you need to supply.

| Layer | Another implementation of the same protocol | A new protocol |
|---|---|---|
| Protocol spec and safety proof | Reuse if the revision and modeling assumptions agree | Adopt an existing spec, or define and verify one |
| Protocol-specific log instance | Reuse if event semantics and action interfaces agree | Implement `LogProtocol` and the local, certificate, and composition interfaces you need |
| Shared log library | Reuse replay, boundaries, closure, bindings, and composition lemmas | Reuse the same library |
| Implementation proof | Supply views, coupling, I/O bindings, and code-path proofs | Supply the same kinds of implementation-specific evidence |

The spec should describe the protocol's allowed behavior independently of the code's structure. Avoid
turning each Rust function into a spec action just to align their boundaries. Likewise, do not weaken an
action's guard merely because a code path is difficult to prove.

If the source spec is written in TLA+, document how its state, initial predicate, and actions correspond
to the Verus spec. Preserve guards, updates, and frame conditions—the fields an action leaves unchanged.
Distinguish the evidence for this translation from the evidence for safety: say what is proved, what is
generated, and what has been checked manually. A proof against the Verus model does not by itself establish
that it matches the original TLA+ file. See the [Raft spec and action mapping](spec/raft-spec.md).

When a spec change is necessary, **report the proposed change and its rationale before making it**, and
keep a reviewable record:

- What behavior does the current spec exclude? Point to the code or an execution that exhibits it.
- Is this an implementation bug, a modeling limitation, or a mismatch in the chosen verification scope?
- Does the change admit more behavior, restrict behavior, or change the observations? Do the claimed properties still hold?
- Which safety proofs, protocol instances, and ports need to be rechecked?

Keep this in `spec-changes.md` and include it in the final report. Results for a revised spec must not be
presented as results for the original target. Nor should two spec revisions be assumed equivalent. The
[OpenRaft spec history](spec/openraft-spec.md) provides an example of documenting these changes.

For a new protocol, start with [LogProtocol](../../src/protocol/ghost_log_core.rs). Supply the types for
states, fields, values, labels, messages, marks, and constants, along with
`init/apply/enabled/action_holds/init_ok/next`. Prove that the initial state is valid and that
`action_holds` implies the spec's `next` relation. Local `enabled` conditions do not replace the proof of
a complete action.

Finish this step with a pinned spec, a list of target properties, and a plan distinguishing direct reuse,
new interface instances, and new proofs.

## 4. Port the code without changing its behavior

Keep porting changes separate from proof instrumentation so that reviewers can inspect both:

```text
Pinned upstream source
    │ diff-1: adaptations required by Verus
    ▼
Rust code accepted by Verus
    │ diff-2: ghost instrumentation and proofs
    ▼
Code with a refinement proof
```

Preserve the module structure, function boundaries, call graph, control flow, update order, and error
handling. Do not merge functions to make segments easier to close, or serialize an interleaved
implementation to simplify the proof.

Some language features and dependencies need adaptation. For each transformation, record its reason,
locations, and semantic justification in `port-audit.md`. Replacing an iterator with a loop, for example,
requires preserving iteration order, early exits, and error propagation. Replacing a collection or codec
requires accounting for its operations, duplicate handling, and encoding semantics. Performance is a
separate question and needs separate evidence.

Prefer `vstd` and existing verified data structures and lemmas. If a shim is necessary, give it only the
guarantees the underlying component actually provides, and distinguish verified implementations from
trusted ones. Marking core protocol logic `external_body` leaves that logic unverified.

Work through ordinary code obligations as well: bounds checks, overflow, `unwrap`, panics, and data-structure
invariants. These proofs can support refinement and vice versa, but they establish different properties.
If panic freedom holds only within a gate, retain that qualification in the claim.

Apply the following rules throughout the port:

- Track compatibility adaptations and bug fixes separately. If you fix the original code, report the original failure and the proof of the fixed version separately.
- Ghost instrumentation must preserve runtime branches, return values, sends, and persistence timing.
- Make unsupported features explicit in the scope and contracts; do not silently delete them.
- Update generated files through their generators. In particular, never hand-edit `src/generated/`: change `transpiler/src/` and regenerate. Follow the generator instructions in other generated files as well.

The [raft-rs port audit](raftrs/port-audit.md) keeps separate ledgers for these two diffs. Its
[diff-2 lint](../../scripts/port_diff2_lint.py) helps detect unregistered edits, but uses syntactic rules
and supports only specific cases. A new port needs its own baseline and configuration. Neither the lint
nor differential testing alone proves semantic equivalence with upstream.

## 5. Define how the log represents implementation state

List the protocol-relevant fields, inputs and outputs, operating modes, and opaque components. Then define
one main relation:

```text
Couple(c, H)
```

This says that implementation state `c` correctly represents the state described by log `H`. Relevant
operations maintain this relation together; its definition can be factored into smaller predicates.
For a direct representation, its core may simply be:

```text
view(c) == replay(H)
```

Compaction, recovery, and more elaborate data structures need a richer relation. If the code stores a
snapshot summary and a suffix, the log can supply the full logical sequence. Prove that the summary
represents the corresponding prefix and that the suffix matches the remaining entries. There is no need
to reconstruct the discarded history from the summary.

Write a field-mapping table. Explain where each spec field comes from, which implementation fields are
omitted, and why the abstraction still supports the target properties. A view must not hide incorrect
behavior by omitting relevant information. Messages and application outputs need mappings too.

The framework's invariant has the following shape:

```text
Inv(c,H) = Couple(c,H)
         ∧ Valid(H)
         ∧ LogInv(H)
         ∧ I(H)
```

`Valid` captures local conditions on effects, `LogInv` establishes the validity of closed segments, and
`I` carries additional relationships within the history. A concrete invariant may also include conditions
on data structures, scope, queues, and certificates. For each clause, identify what it means, which
operation establishes it, which operations preserve it, and which proofs use it.

Use the log as the source of historical evidence. Additional history snapshots, tickets, or permission
tokens should be tied to that history rather than independently tracking protocol progress. At the same
time, keep implementation-specific representation facts in the implementation's coupling relation; they
do not need to become part of the generic library.

### Put the ghost state behind an interface (obligation 1)

A ghost field that code can assign is a field a proof can quietly repair. Declare the log and every other ghost
resource as a handle from [ghost_log_handle](../../src/protocol/ghost_log_handle.rs), held in a `Tracked` field:

| Handle | For | How it changes |
|---|---|---|
| `GLog<P>` | The node's ghost log | `open_with` (or `open` then `certify_with`), `set_next`, `send`, `close_done`, and `mark` / `mark_at`. The permission is given before the records and lists the writes to come; `set_next` records only its next write, `send` only its next message, and `close_done` has nothing left to show. Whole segments computed as a value are recorded through `record_closed` / `record_to` ([ghost_log_stepwise.rs](../../src/protocol/ghost_log_stepwise.rs)), which use these operations: the handle has no operation that takes whole segments. Its type invariant is the log's legality from its start state, well-formedness, and the send rule (Step 7), so they hold at every program point, with no clause in your invariant |
| `GHist<A>` | A grow-only record: messages handed out, messages handed in, replies, a store's history | `push` and `extend_to` (a prefix must be kept); `checkpoint` / `rollback` for a path that did not happen |
| `guarded_resource!(Name, Point, V, Env, ok, step, before)` | Any other ghost value with a rule of its own (a ticket history, a per-node event log) | `update` must show `step(old, new, env)`; `reset` must show `ok`; `rollback` must show `before` |

Rules of use:

- The fields of a handle are private. Code outside the library can read a handle (`g@`, `g.consts()`,
  `g.start()`, `g.perm()`) and call its operations; it cannot build one with chosen contents or copy one back.
- Take what the type guarantees with `lemma_ok()` where a specification needs it stated (for instance, a
  boundary predicate the composition reads). Do not restate it as an assumption.
- A fresh handle can still replace an old one, which the type cannot prevent. Keep the places that create one
  (`GLog::new`, `new_from`, `from_log`, `GHist::new`, a resource's `new` and `reset`) few, and add them to the
  list in [glog_negative_controls.sh](../../scripts/glog_negative_controls.sh), which fails when an unlisted
  site appears.
- Every ghost field of the port gets a kind in the census ([ghost_fields_lint.py](../../scripts/ghost_fields_lint.py)):
  the history, an I/O record, a constant, and so on. A field that is none of these needs a reason to exist.
- A constant (a node id, the spec constants) may stay a plain `Ghost` field if every function that takes the
  struct ensures it unchanged; say so where it is declared.

Not every log fits `GLog`. If legality is conditional, or the start view is fixed late (Timely's progress log),
use `GHist` for the sequence and keep legality in the coupling; record why.

Compare the toy's [Server::couple](../../src/examples/ghost_log_toy/server.rs) with raft-rs's
[coupled](../../src/ports/raftrs/surface/couple.rs), [state and message views](../../src/ports/raftrs/surface/views.rs),
and [mapping tables](raftrs/views.md). Once every relevant field and boundary effect has an interpretation,
prove that construction establishes the initial state and `Inv`.

## 6. Instrument code paths and preserve the invariant

Start with one real entry point and follow its call chain, adding records and proofs as you go. For a
step with exclusive access to the relevant state, use a contract with the following shape. This is
pseudocode; the concrete names and parameters belong to the implementation.

```text
requires
    Inv(c,H)
    Pre(input,c,H)
ensures
    Inv(c',H')
    H' = H ++ Δ
    Effect(input,result,c,c',H,Δ)
```

`Effect` connects the actual input, result, and state changes to the appended records: which request was
consumed, what changed, and which message entered a queue. Merely finding a log that explains the final
state is insufficient. Code that receives 10 but writes and records 20 might preserve a state invariant
while failing to implement the request.

Record through the handle. The log is append-only: every operation of `GLog` ensures the new log is the old one
with records pushed. [GLog::retract_opener](../../src/protocol/ghost_log_handle.rs) is the one narrow exception:
it takes back an opener that is the log's last record (no state write or send after it). It does not permit
discarding certified segments, actual effects, or outputs.

Keep the two I/O records as the code runs (obligation 2). They are `GHist`s beside the log:

- the **send record** grows where a message is handed out, inside the send interface (Step 8), not where the
  log records the `Send`;
- the **receive record** grows where a message is handed in, at the entry point or the read that received it.

The coupling then says that the send record is the log's sends and the receive record is the log's receipts
(`picks(log, sent_of)`, `picks(log, recv_of)` from [ghost_log_exec](../../src/protocol/ghost_log_exec.rs)). Because
the two sides are written at different places, this is a fact the proof has to keep, and a missed send or an
invented receipt breaks it. Reading both records off the log makes the comparison hold by construction and
checks nothing; do that only where the host really keeps no record, and say what ties the log to the host's
events instead (Kademlia's `sent_ok` and `recv_ok`).

The shared core's `Entry<P>` contains `Recv/Tick/Set/Send/Close/Mark`. **Replay applies only `Set` records.**
Action conditions, log-shape constraints, and I/O bindings give `Send/Recv` their meaning. The equality
`replay(H)==view(c)` alone says nothing about whether all actual I/O is represented correctly.

You may record individual effects as they occur or append a group at an appropriate boundary. Either
way, prove the correspondence and account for effects exposed before that boundary. Mako constructs
whole segments at the end of a call; Kad has a dedicated proof for deferred routing-table maintenance.
Both approaches require specific justification for recording effects later.

An action may span two functions: the first can leave an open tail for the second to finish and close.
A single function may also close several segments. Helpers can use narrower contracts, with the caller
restoring the full invariant at the appropriate boundary. Neither every assignment nor every function
boundary needs to coincide with a complete spec action.

Loops need progress invariants—for example, that the effects of the first `i` elements have been recorded
and the remaining suffix is unprocessed. Establish the records' contents, order, and frame conditions.
Account for effects on error, retry, and cancellation paths as well as successful ones.

For concurrent code, place the relevant obligations at permission handoffs. Other threads may append
while a function runs, so the exclusive-access formula `H'=H++Δ` need not describe the entire call. Prove
the contracts for each synchronized append and for each thread's access separately.

For your first proof, follow the toy's `persist(value)` from start to finish, then build the corresponding
chain for one of your own entry points:

| Part of the proof | What the toy does |
|---|---|
| Concrete update | `disk.push` and `ram.push` use `Image::push` to establish that both images represent the sequence extended by `value` |
| Recording | Two calls to `record_set` update the logical entries and the spec's acknowledgment set |
| Action validity | Establish the guard and full state relation for `Label::Append(value)`, then call `record_close` |
| Output binding | A later `ack(index)` requires proof that the acknowledgment is in the logical send set, then transmits and records it |
| Local theorem | `certificate` derives a valid spec execution from the closed log; `path::example` also checks the concrete delivery results |

Successful disk writes and deferred network transmission are choices in the toy's model. Substitute the
contracts of your actual components. Complete this chain for one entry point before expanding to other
branches, operations, and optimizations; this exposes missing action or output connections early.

At this stage, the records must account for the operation's effects and preserve the invariant. The log
may still have an open tail.

## 7. Prove segments valid and reuse the closure rules

### The order inside a segment (obligation 5)

A segment is recorded in this order, and the handle enforces it:

```text
g.open_with(opener, perm, sets)   a receipt or a tick; perm = Perm { label, post, sends }; sets = the writes, in order
g.set_next(field, value) ...      each write must be the next one of sets
g.send(dst, m) ...                each m must be the next message of perm.sends
g.close_done()                    requires: no write left, recorded sends == perm.sends
```

- **The permission is where the action is proved.** `open_with` requires that, from the current state,
  `perm.label` is a spec action (`action_holds`: guard, parameters, updates, unchanged fields) that leaves
  `perm.post` and sends `perm.sends`, and that the writes `sets` lead from the current state to `perm.post`. This
  is the whole action, proved once, before anything is recorded. A step that learns which action it is only
  after its opener (raft-rs: the handler is chosen after the receipt is recorded) uses `open` and then
  `certify_with(perm, sets)` before its first write or message.
- **A write needs the permission.** `set_next` is rejected in a segment with no permission, and for a write
  that is not the permission's next one. A write may repeat a field (a reset, then the new value): the list is
  ordered and holds the intermediate values.
- **`send` needs the permission.** It is rejected in a segment with no permission, and for a message that is not
  the permission's next one. So a message cannot be recorded, and through the send interface cannot leave,
  unless the segment it belongs to is already known to be an action.
- **`close_done` proves nothing.** It requires that no write of the permission is left and that the messages
  recorded are all of the permission's. That the state reached is the permission's follows from the handle's
  invariant. So at every point an open segment is a prefix of one legal action.
- `certify_with` may be called again in the same segment (a later helper knows more); the sends already
  recorded must be a prefix of the new permission's, and the writes it lists must lead from the state recorded
  so far to its post state.
- A helper that records writes inside a caller's segment states them in its contract: raft-rs's `reset`
  requires `reset_can` (its writes are the permission's next ones) and the caller's permission lists
  `reset_sets`.

Why this order, and not "check at close": between the first send and the close, other code runs, and with
concurrency or an early return the close may never be reached. A message already on the wire must not depend
on a proof that comes later. With the certificate first, every prefix of an execution has sent only messages of
certified actions.

When one helper produces a whole segment, write the five steps once and call it; delta-rs's
[`wl_segment`](../../src/protocol/Delta/dist_log.rs) is twenty lines and serves every action of a writer. When
the action spans functions, the permission is given before the first of them records anything and the others
record under it; raft-rs's `ghost_send_perm` and `close_seg_done` ([coupling.rs](../../src/ports/raftrs/coupling.rs))
record a send and close under the permission the handle holds, and a write that is not the permission's next
one leaves nothing for the close to accept.
Code that builds its segments whole at the end of a call (kad) uses `record_closed` or `record_to`, whose
precondition is the same certificate for the complete segments (they record each segment under its permission,
event by event); it must then show separately that no message
left before they were recorded.

### Tickets and permissions (obligation 4)

One open segment at a time is the simple case. When an action's records are spread over several calls with
other actions' records in between (OpenRaft's follower append: accept now, flush later, a step-down in
between), a **ticket** stands for the unfinished action
([ghost_log_tickets](../../src/protocol/ghost_log_tickets.rs)). The spec's order is then the order in which
tickets were opened, and a `Close` names its ticket and the positions of the records it certifies.

The ticket holds the action's permission, and the invariant over the ticket map has four parts. Keep all four,
as one predicate behind a `guarded_resource!` so that every change must show it
(OpenRaft: `tl_ok` in [tickets.rs](../../src/ports/openraft/coupling/tickets.rs), required at every change by
`tl_rule_step` in [tlh.rs](../../src/ports/openraft/coupling/tlh.rs)):

1. **Ticket and segment correspond.** Each open ticket owns exactly the pending records made under it; each
   record belongs to one ticket (`Book::wf`).
2. **Recorded events are within the permission.** Every record made under a ticket is an event its permission
   allows: a write the action makes, a message among the action's messages, in order.
3. **Certification status.** Whether the ticket's action has been certified, and against which state; a send
   under the ticket requires it, as `GLog::send` requires a permission.
4. **Pending events and the close.** The close of a ticket consumes exactly its pending records and shows that
   they are all the permission named; nothing is left pending under a retired ticket.

A ticket may name what it depends on and what it releases (OpenRaft's tickets name two I/O ids: the
certification it waits for, and the release condition on its replies). Messages owed under a ticket go out only
when that condition holds, through the same send interface.

**The simplest interleaving has a ready-made discipline.** If the only thing that falls between your action's
effects is a write of another thread that the spec does not see (Qdrant: a partial snapshot recovery between an
operation's storage writes), use [ghost_log_tickets_env](../../src/protocol/ghost_log_tickets_env.rs). Give your
protocol an environment action that is a stutter (`EnvStutter`), and either drive the ticket history with
`th_begin`, `th_eff`, `th_env`, `th_close`, or keep recording your events in the order they happen and read them
as a ticket history (`tick`): `lemma_tick_close` is then the one obligation at a close (the label's action holds
between the state where the action began and the state it reached). The order in the spec is the order in which
the actions began, so an environment write that falls inside your action comes after it; it must therefore hold
from any state, which is what "a stutter" buys.

If your case has no interleaving, do not introduce tickets. State in the case's record that segments do not
interleave and why (one loop, one request at a time), and use `GLog` directly.

### Closing and the library

Each core `Close(label)` certifies one action. The shared core expresses the action obligation as
`action_holds`; through the handle you meet it at `certify` or `open_with` (or at `record_closed` for a whole segment). The
design's more general interface for closing several actions at once needs a concrete decomposition or an
existing bridge.

Use the library for replay, prefix preservation, and composition rather than reimplementing their
inductive proofs.

| Need | Shared library to consult |
|---|---|
| Appending, replay, boundaries, closure, and the local execution theorem | [ghost_log_core](../../src/protocol/ghost_log_core.rs) |
| Openers, labels, destinations, and whole-segment construction | [ghost_log_local](../../src/protocol/ghost_log_local.rs) |
| The log's handle, grow-only records and guarded resources (obligation 1); the segment order (obligation 5) | [ghost_log_handle](../../src/protocol/ghost_log_handle.rs) (`GLog`, `GHist`, `guarded_resource!`); permissions in [ghost_log_node](../../src/protocol/ghost_log_node.rs) (`Perm`, `certified_from`, `next_send`) |
| Binding queued messages, application outputs, and batch messages to records | [ghost_log_bind](../../src/protocol/ghost_log_bind.rs), [ghost_log_wire](../../src/protocol/ghost_log_wire.rs), [ghost_log_outputs](../../src/protocol/ghost_log_outputs.rs) |
| Persistence certificates and their preservation as the log grows | [ghost_log_certs](../../src/protocol/ghost_log_certs.rs) |
| Typed event exchange | [ExchangeWith / lemma_exchange in ghost_log_core](../../src/protocol/ghost_log_core.rs) |
| Segment exchange and deferred recording | [ghost_log_defer](../../src/protocol/ghost_log_defer.rs) |
| Tickets for unfinished actions and a bridge to a serial explanation | [ghost_log_tickets](../../src/protocol/ghost_log_tickets.rs), [ghost_log_tickets_bridge](../../src/protocol/ghost_log_tickets_bridge.rs) |
| One open action with the environment's stutters between its effects; an event sequence read as a ticket history | [ghost_log_tickets_env](../../src/protocol/ghost_log_tickets_env.rs) |
| Composing node certificates under a causal schedule | [ghost_log_compose](../../src/protocol/ghost_log_compose.rs) |
| Building that schedule from a run: per-call and per-packet contracts instead of schedule premises | [ghost_log_run](../../src/protocol/ghost_log_run.rs) |
| The run model: per-call guarantees and the two I/O records give those contracts (obligation 6) | [ghost_log_exec](../../src/protocol/ghost_log_exec.rs) (`ExecBridge`, `NodeRun`, `theorem_exec_run`); runs with restarts in [ghost_log_crash](../../src/protocol/ghost_log_crash.rs) |

The library supplies common contracts; each instance establishes their premises for its protocol and
execution. Templates do not eliminate the reasoning about what an action means. When something is
missing, decide whether it is a protocol-specific rule or a reusable lemma. Put the former in the
protocol instance. For the latter, define a general contract, extend the shared library, and reverify
affected callers.

Three common implementation patterns illustrate this division of work:

| Pattern | Main proof work | References |
|---|---|---|
| Batching or interleaved action effects | Interpret each batch component; prove any required commutation conditions, then certify the resulting segments | [raft-rs batch mapping and BR1/BR2](raftrs/coupling.md); [contract experiment](../../experiments/ghost-log/contract-example/README.md) |
| Snapshot / compaction | Show that the new representation still denotes the full logical state; a representation change may leave the spec state unchanged | [Toy Image](../../src/examples/ghost_log_toy/image.rs); [raft-rs log_view_over](../../src/ports/raftrs/raft_log.rs) |
| Crash / recovery | Tie storage to certified history and use that history to explain the loaded and recovered state; prove a spec action if recovery changes spec state | [Toy crash/load/restore](../../src/examples/ghost_log_toy/server.rs); [raft-rs certificates](../../src/ports/raftrs/certs.rs) and [new_from_store](../../src/ports/raftrs/raw_node.rs) |

A `Mark` changes no replay state and certifies no spec action. Recording a representation change or host
event as a mark still requires the relevant coupling, I/O, or environment proof. It cannot hide a state
change or observation that the spec needs to explain.

Whether exchange is needed depends on the chosen interpretation of effects. Writes to different fields
are not necessarily independent: they may affect guards, values read, or observation order. Kad's
[defer instance](../../src/protocol/Kademlia/defer.rs) shows how to prove that maintenance segments commute
with particular protocol segments.

Exchange changes the proof's interpretation order. The original execution, actual observations, and
certified prefix remain subject to their contracts. An open tail neither authorizes arbitrary output
nor guarantees that the work can eventually be closed.

### GroupValid and LogLegal over a ticket history

The paper's invariant has two predicates over the log. In the ticket library each is one definition
(since 2026-11-20; before, the clauses were spread over `path_ok`, `log_refines_from` and `ticket_ok`):

| Paper | Definition | Clauses |
|---|---|---|
| **LogLegal** | `log_legal(s0, h, c)` ([ghost_log_tickets](../../src/protocol/ghost_log_tickets.rs)) | in ticket order, every certified group is its labelled action of the specification (`action_holds`) from the state the groups before it leave (`legal_path`, `group_legal`) |
| **GroupValid**, the history's part | `group_valid_hist(s0, h)` (same file) | the certified groups are in ticket order (`sorted`); each has a segment's shape (`shapes_ok`: one opener, at the front; pendable records; a label compatible with its trigger; every send routed, `dst_ok`); the regrouping accounts for every record (`accounted`: the raw replay is the certified state followed by the pending records) |
| **GroupValid** | `group_valid(s0, h, b)` ([ghost_log_tickets_bridge](../../src/protocol/ghost_log_tickets_bridge.rs)) | `group_valid_hist`, the ledger is well formed over the history (`b.wf(h)`: every pendable record has one owner, the open tickets own exactly the pending records, the retired tickets are exactly the certified groups), and every certified group opens with an opener (`groups_opened`) |

`ticket_ok(s0, h, b, c)` is `group_valid(s0, h, b) && log_legal(s0, h, c)`: the two side by side, neither a
premise of the other. `log_refines_from(s0, h, c)` is `group_valid_hist(s0, h) && log_legal(s0, h, c)`, the
form that needs no ledger (`theorem_tickets_refines_from` takes only the history). Read `log_legal` with
`group_valid`: the state an action is judged from is the fold of the groups before it, which is the state of the
run only when the grouping is valid.

Three notes on the split:

- `path_ok` stays (the insertion and concatenation lemmas are stated over it); `lemma_path_ok_split`
  ([ghost_log_tickets_split](../../src/protocol/ghost_log_tickets_split.rs)) says it is exactly
  `shapes_ok && legal_path`. No clause was added or dropped: the new `ticket_ok` and `log_refines_from` are the
  old ones regrouped.
- Routing (`dst_ok` inside `group_shape_ok`) is counted with GroupValid: it constrains where a recorded send
  goes, given the group's label and trigger, and says nothing about the specification's action.
- In the sequential log the correspondence is: `log_inv_from` (every closed segment is its action) is LogLegal;
  `wf` and `routed` are GroupValid, which is nearly trivial there (segments are contiguous, so there is no
  regrouping to account for; what is left is the shape of a segment and the routing of its sends). `routed`
  stands beside `wf` there for historical reasons; the definitions were not renamed.

`scripts/ticket_predicates_negative_controls.sh` weakens each predicate in turn (LogLegal without
`action_holds`, GroupValid without `accounted`) and checks that verification fails.

## 8. Connect the proof to I/O, persistence, and system properties

`LogInv` gives the closed log a valid spec interpretation. The final claim also needs a connection to the
program's actual behavior. Work backward from the final theorem's premises and check where each one
comes from.

**The send interface (obligation 3).** Find every place a message leaves the verified code: a write into a
packet buffer, a push onto the queue the host drains, a call into a store or a transport shim. Route each
through a function whose precondition says that the message is recorded:

```text
fn send_x(<the bytes or the message>, sent: &mut Tracked<GHist<Msg>>, Ghost(log), Ghost(m))
    requires sent_last(log, m),          // m stands in the log as the last segment's send
             m == view(<the bytes or the message>)
    ensures  sent@ == old(sent)@.push(m) // the send record grows here, and only here
```

- The interface takes the log as a ghost argument (or the struct that holds its handle); it does not need to
  change it. By obligation 5 the log holds that send only if its segment was certified.
- If the thing that performs the send is a trusted shim (an object store's `put`, a socket), put the
  precondition on the shim itself, so that it is checked where the bytes leave and not only in a wrapper a
  caller could skip. delta-rs's `put_opts` requires `put_recorded`; before DL7 it required the guarantee
  predicate directly, and an execution that put and never returned was covered only by that.
- One interface per kind of message is fine (quinn has six). What matters is that no emission site is left
  outside: list the sites in the case's record, and list the outputs the spec does not model (quinn's three
  BLOCKED frames) as explicitly unbound.
- While the coupling is not in force (before the node is configured, after the spec closed the connection)
  the interface may ask nothing, under an explicit ghost condition; say where that condition comes from.

**IOMatch, both halves (obligation 2).** With the send record written in the interface and the receive record
at the entry points (Step 6), state the match once, in the invariant every entry point keeps:

```text
io_ok:  sent_record  == picks(log, sent_of)      // everything handed out is a recorded send, in order
        recvd_record == picks(log, recv_of)      // every receipt the log names was handed in
```

Bind the consumed request to the segment's input and outgoing messages to records with the right contents,
destination, and identity. Preserve that relation as outputs move through queues, wait, and are removed, all
the way to the declared output boundary. At a point between a record and its hand-out the log is ahead of the
send record by that one message; a boundary predicate may say so (delta-rs's `io_le`), but the invariant at an
entry point's return is the equality. If an unverified host performs the physical transmission after the
interface, state its obligation explicitly.

The required relation depends on the observation model. Some network models allow logical sends that are
never delivered, or several logical messages representing one batch. This does not justify treating all
outputs as sets or ignoring order and multiplicity. Explain every decomposition, filter, and unmodeled
output. A relevant output must not escape its binding obligation through `need=None`.

**Delayed sends and open tails.** A recorded send still needs a valid action interpretation. When the
output becomes visible, either certified history already covers it or an additional proof must explain it
under the observation model. A promise to check it at a later `Close` does not establish that the current
observation is valid. Whether the send function needs a separate proof depends on what earlier contracts
have established and carried forward.

**Persistence and recovery.** Bind persistence certificates to the data actually submitted to storage,
the completion result, and the corresponding log prefix. Prove that recovery reads data from storage
satisfying that contract; choosing an arbitrary valid spec state is not enough. The ghost log does not exist
at runtime and cannot recover lost data for the program. Its role is to retain proof evidence. If partial
writes, failed writes, or crashes during recovery are allowed, include them in the storage model and
function contracts.

**Distributed composition (obligation 6).** The local `theorem_log_refines` produces a spec execution for one
closed log. The claim is about the system, so finish with one theorem per case that has no schedule and no
causality among its premises. It is built in four layers; each is an instance of a library trait.

1. **The distributed spec.** Nodes, messages, a network, `dnext`, an invariant `dinv`, and a safety theorem
   from `dinv`. Write a component you do not verify (an object store, a peer) as a node too, with the actions
   its contract allows.
2. **`ComposeProtocol`** ([ghost_log_compose](../../src/protocol/ghost_log_compose.rs)): how one closed segment
   of a node is one `dnext` step (`dstep`, `lemma_step`), what the network must hold before a segment runs
   (`admits`), and `lemma_init`. `theorem_compose` then turns certified logs and a causal schedule into a
   behavior with `dinv` at every point.
3. **`RunProtocol`** ([ghost_log_run](../../src/protocol/ghost_log_run.rs)): which packet a segment consumes and
   which it emits. `theorem_run` builds the schedule, so `sched_ok` and `causal` stop being premises; what is
   left is C1 (a node runs one segment at a time) and C2 (every consumed packet was emitted by a closed segment
   that began earlier).
4. **`ExecBridge`** ([ghost_log_exec](../../src/protocol/ghost_log_exec.rs)): how the host's messages are read
   and recorded. Describe each node's run as a `NodeRun`: its log and its two I/O records at every call
   boundary, and the calls' times. `theorem_exec_run` derives C1 and C2 from:
   - `node_ok`, which is yours to prove from the invariant: every call only grows the log and the records, and
     at every boundary both halves of IOMatch hold. This is where obligations 1, 2, 3 and 5 are used;
   - P1 to P3, which stay trusted: a node's calls do not overlap; a message a call was handed is addressed to
     that node and was handed out by a call that had returned before.

The case's theorem then has this form (delta-rs's `theorem_exec_delta`, quinn's `theorem_exec_quinn`):

```text
requires  every verified node's run is made of verified calls from a fresh state
          every contract node keeps its contract          (a store, a peer: gate class 2)
          P1..P3
ensures   the logs form a behavior of the distributed spec, ending at the nodes the hosts hold
          dinv there, hence the spec's safety properties
          what each node reported agrees with that state
```

Things to get right:

- **A component you do not verify is one certified node**, not a closed-world premise. Its contract is "its
  log is certified as the spec's node and its calls keep the per-call guarantees". Before DL7, delta-rs assumed
  that every version of the store was some writer's put and every view a prefix of the store's history; both
  now follow from the store's node and P2/P3.
- **Choose call boundaries where the log is closed and IOMatch holds**, and so that a message is handed out by
  a call that ends before the receiver's call begins. For a sans-IO core these are its entry points. For a
  loop that awaits its own I/O (delta-rs's commit loop), a call is the stretch that ends when a request has
  been recorded and is about to be handed to the store.
- **Tie the last state to the code.** The behavior's last state is each log replayed; state what the node told
  its application as a field of that state, so that "reports agree" is a conclusion and not a separate lemma.
- A network that consumes its messages (FIFO queues, pools) needs its own argument over the stamps' schedule
  (`stamp_sched`), as Timely's `run.rs` gives for its progress queues. Runs with restarts use
  [ghost_log_crash](../../src/protocol/ghost_log_crash.rs).
- Check the theorem is not vacuous: an `assert(false)` at its end must fail (Step 11).

The [contract framework §5.4 and §5.5](theory/contract-framework.md) list how each case meets C1 and C2.

See raft-rs's [bindings](../../src/ports/raftrs/surface/bindings.rs),
[composition bridge](../../src/ports/raftrs/compose_bridge.rs), [run-model bridge](../../src/ports/raftrs/exec_bridge.rs), and
[composition notes](raftrs/composition.md); delta-rs's [bridge](../../src/ports/deltars/coupling/dist_bridge.rs) for a case
with a contract node; OpenRaft's [bridge](../../src/ports/openraft/exec_bridge.rs) for one with tickets. Timely's
[environment-event composition](../../src/protocol/Timely/ghost_log_compose.rs) shows how to include
steps taken by the environment as well as by nodes.

You should now be able to trace the final property back to real entry points, state changes, and output
boundaries. Every connection left unproved must have an explicit environmental contract or scope limit.

## 9. Diagnose failures before changing the proof target

When verification fails, identify the cause before changing the code or contracts.

| Cause | Response |
|---|---|
| A missing mathematical fact or SMT hint | Add a lemma, loop invariant, frame fact, or trigger without changing the intended claim |
| An incorrect view, record, or binding | Correct the interpretation and check its other users |
| A path that violates the spec or can panic | Preserve the failed obligation, try to reproduce it on unmodified upstream code, and record a finding |
| A limitation in the spec's model | Follow Step 3's process for reporting the change and its effect on the properties |
| Uncovered host, library, or concurrent behavior | Make the gap explicit in the scope or trusted assumptions, or verify the missing component |

Every new `requires` clause needs a source. If the original caller cannot establish it, the proof's scope
has changed. If it excludes a discovered bug, report that as a finding or limitation. Do not bury the
condition in an invariant and present the result as unconditional.

Do not conceal unfinished obligations with `assume`, `admit`, vacuous contracts, or additional
`external_body` annotations. When a trusted boundary is necessary, record its guarantee, provider,
justification, and effect on the claim. Mark temporary placeholders as unfinished and exclude them from
completed-proof claims. Track trait and external-interface contracts used by verified bodies as well.

A finding should connect the failed obligation to the missing condition, an upstream execution that
exhibits it, its impact, and any fix and revalidation. Testing can establish reachability; a failed proof
alone does not establish an upstream bug. See the [raft-rs findings](raftrs/findings.md) and
[Kad findings](libp2p/findings.md).

## 10. Give reviewers a single starting point

Organize the project so that reviewers can find the definitions and trusted promises that determine
what the proof means. Keep the machine-checked derivations at their use sites or in proof modules.
A new case can use the following layout; existing cases differ in some names.

```text
src/ports/<case>/
  <original modules>.rs      Original logic, ghost records, and local proofs
  surface/
    views.rs                 Interpretation of states, messages, and results
    scope.rs                 Supported configurations and boundary conditions
    couple.rs                Main coupling relation and invariant definitions
    bindings.rs              Actual I/O related to log records (the send interfaces, IOMatch)
    trusted.txt              Trusted interfaces, assumptions, and reasons
  coupling.rs                Preservation and segment proofs
  compose_bridge.rs          Connection to system theorems, where needed
  exec_bridge.rs             The run model's bridge and the case's end-to-end theorem

docs/ghost-log/<case>/
  README.md                  Goals, versions, reading order, reproduction commands
  port-audit.md              Ledger of changes from upstream
  gate.md                    Scope and the source of each premise
  host-contract.md           Guarantees required of the host and unverified components
  spec-changes.md            Spec changes and their effects, or an explicit record of none
  findings.md                Failed obligations and confirmed issues
  audit-surface.md           Index for human review
```

Small cases can combine these documents while retaining the relevant sections. `surface/` holds the main
definitions; `audit-surface.md` is the review entry point. Link to spec and library definitions rather
than duplicating them. The index should cover the definitions on which the final theorem, entry-point
contracts, and bindings depend. For generated definitions, retain enough information to review and
reproduce the path from schema through generator to output.

| Review area | Questions to answer |
|---|---|
| Spec and target theorem | Do they express the requirements and establish the claimed properties? |
| Views and `Couple` | Do they faithfully represent the implementation, including all relevant state? |
| Event semantics, labels, and rule premises | Do the actions and exchange rules capture the intended behavior, observations, and equivalence? |
| I/O bindings | Are actual messages and results covered with the required identity, order, and multiplicity? Are both halves of IOMatch stated against the host's records? Is any emission site outside a send interface? |
| Ghost state | Is every ghost field behind a handle or a constant? Which sites install a fresh handle? |
| The end-to-end theorem | Are its premises only the verified calls, the contract nodes and P1 to P3? Is anything about the schedule or the network's contents still assumed? |
| Gate and host contracts | What behavior is excluded, and can callers satisfy the premises? |
| Trusted interfaces and verification configuration | Which bodies or semantics remain unchecked, and what guarantees does the proof assume? |
| Port changes | How does the verified version differ from the claimed upstream version? |

Once the goal, semantic interfaces, and trusted boundaries have been reviewed and the relevant proofs
have passed, reviewers need not reconstruct every SMT derivation. Moving definitions into `surface/`,
however, does not establish that the audit is complete. New protocols and trusted interfaces may add
review work; there is no fixed promise that every system needs only a handful of definitions checked.

The existing [audit_surface.py](../../scripts/locality/audit_surface.py) collects definition dependencies
from configured roots and lists entry-point and host contracts. Register the new case's roots, entries,
traits, and categories. A separate crate needs its own VIR export. A passing index check does not rule
out a semantic change to a definition with the same name; reviewers still need the source diff.

You can reuse [trusted_manifest_lint.py](../../scripts/trusted_manifest_lint.py) for a new port:

```bash
python3 scripts/trusted_manifest_lint.py \
  --port src/ports/<case> \
  --manifest src/ports/<case>/surface/trusted.txt
```

Replace `<case>` with the case name. The lint detects missing or stale entries; it does not validate the
trusted guarantees themselves. Include trust annotations, external dependencies, and build exclusions
that the script does not cover in the review as well.

Consult the indexes for [raft-rs](raftrs/audit-surface.md), [Kad](libp2p/audit-surface.md),
[Mako](mako/audit-surface.md), and [Timely](timely/audit-surface.md). Mako is a separate crate using an
exported spec at a pinned revision with patches. Its [verify.sh](../../src/ports/mako/verify.sh) manages
verification separately; results for the main crate do not cover it.

## 11. Verify and prepare a reproducible handoff

Use targeted checks during development. Before handing off the work, verify all modules in the case's
scope, its protocol and shared-library dependencies, and affected existing cases. A shared-library change
requires checking its other users; a spec change requires checking its property proofs and affected ports.

For the main crate, the full build entry point is documented in [CI](../../.github/workflows/ci.yml):

```bash
scons --verus-path="$VERUS_BIN" --skip-dotnet
```

This does not automatically cover separate crates or programs under `experiments/`. Add the new case to
the module tree and verification commands. Exporting VIR with `--no-verify`, compiling with Rust, or
checking zero target functions does not constitute a completed proof.

Include the following in the case's reproduction script or CI:

- Verification results, exit codes, and counts, checked against the declared module and entry-point coverage.
- Consistency checks for port changes, generated files, trusted manifests, and the review index.
- Differential tests against upstream for changes that could affect port fidelity, using the same inputs, configurations, and observations.
- The six obligations' negative controls, each of which the verifier must reject: a put or send with no record;
  a record for another message than the one sent; a segment certified without the guarantee its action needs; a
  report made while a message of the node may still take effect; `assert(false)` at the end of the end-to-end
  theorem. delta-rs's are in [negative_controls.py](../../scripts/deltars/negative_controls.py) (`dl7-*`). The
  handles' own controls ([glog_negative_controls.sh](../../scripts/glog_negative_controls.sh): a private field
  written, a send in an uncertified segment, a history rewritten, an unlisted fresh-handle site) run for every
  case; add your sites to its list. The ghost-field census
  ([ghost_fields_lint.py](../../scripts/ghost_fields_lint.py)) must give every ghost field a kind.
- A few meaningful negative tests for critical bindings or recovery guarantees. Sending the wrong payload, skipping persistence, or corrupting a compacted representation should fail the relevant proof obligation, not merely fail to compile. The [toy's negative-test script](../../scripts/ghost_log_toy_negatives.py) provides examples.

Record the commit, full commands, toolchain versions, exit codes, verification scope, and results.
Distinguish targeted from full runs, and retain historical reports as historical evidence rather than
substitutes for verification of the current revision.

The handoff should let another developer find:

1. The upstream revision, port changes, and precise verification scope.
2. The spec, target properties, and every spec change.
3. The proof chain from initialization through entry-point invariants, segment certification, the send interfaces and IOMatch to the end-to-end theorem, with a point-by-point record of the six obligations (what stands, where, and what is left open).
4. A review index covering semantic definitions, trusted contracts, and environmental assumptions.
5. Reproduction commands and results for the delivered revision.
6. Findings, unfinished obligations, and unsupported behavior.

Use the same process when adding a feature or optimization. A representation change affects `Couple`;
a change in effects affects recording and bindings; a change in how actions are executed may require
new segmentation or exchange proofs; an environmental change affects boundary contracts. Reuse the
library and protocol proofs where their contracts still apply, and add new semantic definitions and
premises to the same review index.
