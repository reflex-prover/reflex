# Agent playbook: verify a Rust system end to end

This file is written for an AI coding agent (and for the person directing it). It turns the
[verification guide](verification-guide.md) into an ordered run: what to build in each phase, which
existing case to copy from, the check that ends the phase, and when to stop and ask a person.

The guide is the reference for *how*; this file is the order of work and the rules. Where the two
disagree, the guide and the library source win. Tell the maintainers.

## What the person gives you

| Input | Example |
|---|---|
| The system and the component | `quinn`, the stream layer of `quinn-proto` |
| A pinned upstream revision | a commit hash or a release tag |
| The property they care about | "bytes are delivered in order and at most once" |
| A spec, if one exists | an RFC, a TLA+ model, a paper; otherwise you write one |
| A Verus binary | the absolute path to the latest stable release, with its matching Rust toolchain |

If the component or the property is missing, ask before starting. Everything else you can propose.

## Rules that hold in every phase

1. **The port changes no logic.** Change only what Verus rejects, and list every change in the case's
   `port-audit.md`. Keep module structure, function boundaries, control flow, update order and error
   handling. Never merge functions or serialize interleaved code to make a proof easier.
2. **The spec stays abstract.** It describes the protocol, not the code. Do not add an action per Rust
   function, and do not weaken a guard because a path is hard to prove. Report every spec change with its
   reason before making it (guide §3).
3. **No shortcuts in the proof.** No `assume`, no `admit`, no `external_body` on protocol logic, no
   vacuous contract. A trusted boundary is allowed only for code outside the component (network, disk,
   clock, codec), and each one is listed with what it promises and who provides it.
4. **A failed proof is information.** Diagnose it with the table in guide §9 before changing anything. If
   the code can violate the spec, keep the failed obligation, reproduce it on the unmodified upstream
   with a test, and record a finding. A new `requires` that the real caller cannot establish is a scope
   change, and you say so.
5. **Ghost state changes only through the library's handles.** The log is a `GLog`; I/O records are
   `GHist`. A segment gets its permission before its first record, and every write and message recorded
   is the permission's next one.
6. **Generated files are regenerated, not edited.** See `CLAUDE.md` for how to tell which code is
   generated.
7. **Report what ran.** Every result names the commit, the command, the Verus version, the count and the
   exit code. A targeted run is called a targeted run.

## Phases

Each phase ends with a check. Do not start the next phase while the check fails. Commit at the end of
each phase so that a failed later phase can be bisected.

### Phase 0. Set up and calibrate

- Unless you were given the latest stable Verus, install it as the [quick start](../quickstart.md#check-the-proofs)
  does, with the Rust toolchain it was built with, and use that binary for every check below.
- Run the toy example from the [quick start](../quickstart.md#check-the-proofs) and confirm 0 errors
  (a release later than the quick start names may change the count slightly).
- Read, in this order: guide "six obligations" table; the toy
  ([model](../../src/examples/ghost_log_toy/model.rs), [server](../../src/examples/ghost_log_toy/server.rs));
  one small finished case end to end. Use **delta-rs** if your system has one action at a time
  ([roadmap §9.1](delta-rs/roadmap.md)), **quinn** for a two-endpoint protocol
  ([roadmap §9](quinn/roadmap.md)), **OpenRaft** if actions interleave and you will need tickets.

*Check:* the toy verifies with the person's Verus binary.

### Phase 1. State the claim (guide §1)

- Write `docs/ghost-log/<case>/README.md`: implementation and pinned revision, entry points, the spec
  and the properties, what is observed, scope, environment contracts, versions.
- Pin upstream: add `third_party/<case>.lock` and `scripts/fetch_<case>.sh`, copied from
  [fetch_quinn.sh](../../scripts/fetch_quinn.sh).

*Check:* the claim fits in one sentence: which entry points, at which revision, satisfy which
properties, under which assumptions.
**Ask the person** to confirm the component boundary and the properties.

### Phase 2. Spec and its safety proof (guide §3)

- Put the spec under `src/protocol/<Proto>/`: state, `init`, actions with guards, updates and frame
  conditions, messages. If another case already has the protocol (Raft, TCP, QUIC streams, Percolator,
  Kademlia), reuse it.
- Prove the safety properties over the spec's behaviors. Model-check first if a proof attempt keeps
  failing; a counterexample is cheaper than a stuck proof.
- Implement `LogProtocol` for it ([ghost_log_core.rs](../../src/protocol/ghost_log_core.rs)) and the
  node-level instance; copy the shape from [Delta](../../src/protocol/Delta/) or
  [Quic](../../src/protocol/Quic/).
- Write `docs/ghost-log/<case>/spec.md`: the source of each action and every place the spec differs from
  its source.

*Check:* the spec modules verify with 0 errors and contain no `assume`/`admit`. The safety theorem is
stated over the raw `init`/`next`, with no extra constraint hidden in the transition relation.
**Ask the person** to review the spec and the property statements. This is the part a proof cannot
check for them.

### Phase 3. Port (guide §4)

- Copy the component's modules into `src/ports/<case>/`, keeping file and function names. Add the module
  to `src/ports/mod.rs`.
- Make Verus accept it with the smallest changes. Record each kind of change once in
  `docs/ghost-log/<case>/port-audit.md` with its sites and why it preserves behavior.
- Replace dependencies outside the component with shims that promise only what the real dependency
  gives. Prove panic freedom, bounds and overflow as you go.
- Port or write differential tests that run the port and upstream on the same inputs.

*Check:* the port verifies with no ghost log yet; the differential tests pass; every line that differs
from upstream is covered by a ledger row.

### Phase 4. StateMatch: how the log represents the state (guide §5)

- Define the view from concrete state to spec state and the coupling `view(c) == replay(log)`, plus any
  representation invariant (compaction, snapshots, caches).
- Put the log behind a handle: a `Tracked<GLog<P>>` field with a wrapper type, so that no code path can
  assign it (obligation 1). Copy [delta-rs `WLog`](../../src/ports/deltars/coupling/writer.rs).
- Write the field-mapping table in `docs/ghost-log/<case>/coupling.md`.

*Check:* `scripts/statematch_lint.py` and `scripts/ghost_fields_lint.py` accept the case; the
constructor establishes the invariant.

### Phase 5. Record the effects (guide §6 and §7)

Work one entry point at a time, following its call chain.

- Before the first record of a segment, build the permission: the action's label, its post state, its
  writes in order, its messages. Prove there that this is one enabled spec action, then
  `open_with` / `certify_with`.
- Record each write with `set_next` and each message with `send`. Close with `close_done`.
- A helper shared by several actions states in its contract which writes it records and in which order;
  each caller lists them in its permission. See raft-rs `reset` and `reset_sets` in
  [raft.rs](../../src/ports/raftrs/raft.rs).
- If actions interleave (one action's effects are still owed while another runs), use tickets
  ([ghost_log_tickets.rs](../../src/protocol/ghost_log_tickets.rs)); copy
  [OpenRaft](../../src/ports/openraft/coupling/tickets.rs).

*Check:* every public entry point requires and ensures the invariant, and states how the log grew
(`scripts/locality/step_contracts.py` reports no gap for the case). The module verifies at Verus's
default resource limit.

### Phase 6. The I/O boundary (guide §8)

- Find every place a message leaves or enters the component. Route each send through an interface whose
  precondition is "this message is recorded in the log"; record each receipt where the bytes arrive.
- Keep the two host-side records (`sent`, `received`) as `GHist`, and prove IOMatch in both directions
  as part of the invariant.
- Bind storage and restart: what is durable, and which log prefix a restart may resume from.

*Check:* `scripts/io_boundary_lint.py` accepts the case; no send site bypasses an interface.

### Phase 7. Compose to the top theorem (guide §8)

- Instantiate the run model ([ghost_log_exec.rs](../../src/protocol/ghost_log_exec.rs),
  [ghost_log_run.rs](../../src/protocol/ghost_log_run.rs)) for the case and prove
  `theorem_exec_<case>`: any run of the nodes, under premises about single calls and single packets
  only, is a behavior of the distributed spec, so the safety properties of Phase 2 hold of it.
- Copy [quinn's exec_bridge](../../src/ports/quinn/connection/streams/exec_bridge.rs) or
  [delta-rs's dist_bridge](../../src/ports/deltars/coupling/dist_bridge.rs).
- List every premise of the top theorem in `docs/ghost-log/<case>/host-contract.md` with who must
  establish it.

*Check:* the top theorem verifies, and its premises mention only the host and the environment, never a
fact about the protocol's own state.

### Phase 8. Evidence and handoff (guide §10 and §11)

- Negative controls: each of these edits must make verification fail. A send with no record; a record
  for a different message; a segment certified without what its action needs; `assert(false)` at the
  end of the top theorem. Script them as in
  [negative_controls.py](../../scripts/deltars/negative_controls.py).
- Verify the whole crate, not only the case: `scons --verus-path="$VERUS_BIN" --skip-dotnet`. A change
  to the shared library must leave every other case at 0 errors.
- Run `scripts/ci_local.sh` and fix what it reports.
- Write `docs/ghost-log/<case>/findings.md` (each with its upstream witness),
  `verification-summary.md`, and add the case's row to the tables in
  [README.md](../../README.md) and [docs/ghost-log/README.md](README.md).

*Check:* whole crate 0 errors; all negative controls rejected; the report below is filled in.

## When to stop and ask

- The component boundary or the properties are unclear (Phase 1).
- The spec needs a change that admits more behavior or changes what is observed (Phase 2 and later).
- A proof fails and the cause looks like a real defect in upstream: report the witness before fixing.
- A premise would have to go on the host that the real host does not obviously satisfy.
- The same obligation has failed after several different attempts. Say what was tried.

Do not stop for ordinary proof work: missing lemmas, triggers, loop invariants, resource limits.

## Final report

```text
Case, upstream revision, this repository's commit
Claim (one sentence)
Top theorem: name, file, premises
Spec: source, actions, properties, every change from the source
Port: lines kept verbatim / adapted, ledger rows
Trusted: each contract, what it promises, who provides it
Outside the scope: features and paths not covered
Findings: each with the failed obligation and the upstream witness
Verification: command, Verus version, verified / errors, exit code, wall time
Negative controls: how many, all rejected or not
Open obligations
```
