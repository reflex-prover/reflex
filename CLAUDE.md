# CLAUDE.md - ReFlex Project Guide

## Important: Generated Code Policy

The rule is about **provenance, not path**. `src/generated/` holds two kinds of code, and
they carry different rules.

**Transpiler-emitted code — do NOT hand-edit.** Anything the transpiler actually produces must
keep coming from the transpiler. To add proofs or fix assumes there, improve the proof
generation in `transpiler/src/` and regenerate. Do NOT delegate to manual implementation code
or use "clone-delegate-extract" patterns. An edit here is silently lost on the next
regeneration, which is the whole reason for the rule. Read `TODO.md` Phase 12 for the full plan.

**Hand-written bodies preserved inside generated files — edit them directly.** Functions listed
in `skip_functions`, and the helpers that live in a generated file without appearing in any
config, are never emitted: regeneration copies them through verbatim. The divergence risk the
rule guards against does not exist for them, so treating them as untouchable only blocks work
(it stalled 53 Phase 54 trigger annotations) without protecting anything.

Do not decide which kind you are looking at by reading the config, and do not infer it from a
function *not* being listed somewhere — that inference was made once and was wrong for all 74
functions it covered. Measure it:

```bash
python3 scripts/classify_trigger_notes.py --fresh-dir <dir>   # diffs against fresh transpiler output
```

If a function does not appear in fresh transpiler output, it is hand-maintained and you may
edit it in place. If it does, change the transpiler instead.

## Project Overview

ReFlex proves that existing Rust implementations of distributed protocols refine abstract protocol
specifications, in Verus. The code is ported with its logic unchanged; a ghost log records its effects;
the proof shows that the log explains the real state and I/O and is a sequence of legal spec actions;
a shared library composes the nodes into a behavior of the distributed spec.

Read these before working:

| For | Read |
|---|---|
| What the project is, the verified systems, quick start | `README.md` |
| Verifying a new system end to end (phases, checks, rules) | `docs/ghost-log/agent-playbook.md` |
| How each proof step is done, with the library interfaces | `docs/ghost-log/verification-guide.md` |
| The method and where the reusable code lives | `docs/ghost-log/README.md` |
| A case's scope, coupling, port ledger, findings | `docs/ghost-log/<case>/` |

## Working rules

- **Ported code keeps upstream's logic.** Change only what Verus rejects and record every change in the
  case's `port-audit.md`.
- **Specs stay abstract.** No action per Rust function; no guard weakened to pass a proof. Report a spec
  change and its reason before making it.
- **No proof shortcuts.** No `assume`, no `admit`, no `external_body` on protocol logic. Trusted
  boundaries are for code outside the component and are listed with what they promise.
- **Ghost state changes only through the library's handles** (`GLog`, `GHist` in
  `src/protocol/ghost_log_handle.rs`). A segment gets its permission before its first record; each write
  (`set_next`) and message (`send`) recorded is the permission's next one; `close_done` ends it.
- **A failed proof is diagnosed before anything changes** (guide §9). A suspected upstream defect needs a
  witness on unmodified upstream code before it is called a bug.
- **Report what ran:** commit, command, Verus version, verified/errors, exit code. A targeted run is not a
  whole-crate result.

## Verify

```bash
# One module (targeted; Verus still loads the whole crate, so expect minutes)
"$VERUS_BIN" --cfg vstd_hash_wf --crate-type=dylib src/lib.rs --verify-module ports::deltars::coupling::dist_bridge

# One function
"$VERUS_BIN" --cfg vstd_hash_wf --crate-type=dylib src/lib.rs --verify-only-module <module> --verify-function <name>

# The whole crate: library, specs, safety proofs, every case
"$VERUS_BIN" --cfg vstd_hash_wf --crate-type=dylib src/lib.rs

# The GitHub Actions workflow, locally (one log per job under ci-local/)
scripts/ci_local.sh            # all jobs
scripts/ci_local.sh rolling    # a subset: format test lint verify rolling drift
```

`--cfg vstd_hash_wf` is for Verus 0.2026.12 and later, whose standard-library specifications track hash-table
well-formedness (`scripts/verus_cfg.sh "$VERUS_BIN"` prints the flag for the Verus at hand). The cases need such
a release; `src/ports/hash_wf.rs` and `docs/dev/verus-2026-12.md` say what the ports take on trust there.

Verify at Verus's default resource limit; CI does. A change to `src/protocol/ghost_log_*.rs` or to a spec
needs the whole crate, because every case depends on them.

**Requirements:** the latest stable Verus release and the Rust toolchain it was built with, installed as
[the quick start](docs/quickstart.md) does; Python 3; and `scons` (`pip install scons`) for the full build
(`scons --verus-path=/path/to/verus`). In `scripts/ci_local.sh`, the `rolling` job checks the newest rolling build,
so that we know a coming release does not break the proofs; the pinned `verify` job (release/0.2026.08.02.b677dd5,
rustc 1.97.1) predates what the cases need and is not part of the gate.

## Code Organization

| Location | Contents |
|---|---|
| `src/protocol/ghost_log_*.rs` | Shared library: log core, handle and permissions, tickets, I/O records, persistence certificates, composition, run model |
| `src/protocol/<Proto>/` | Specs and safety proofs: `Raft`, `RaftOR`, `TiKV`, `Tcp`, `Kademlia`, `Timely`, `Quic`, `Delta`, `Qdrant` |
| `src/ports/<case>/` | Ported implementations: `raftrs`, `openraft`, `tikv`, `smoltcp`, `kad`, `timely`, `quinn`, `deltars`, `qdrant`, `mako` |
| `src/examples/` | `ghost_log_toy` (start here), `relay.rs` (smallest composition) |
| `docs/ghost-log/` | Method, guide, playbook, per-case records |
| `scripts/` | `ci_local.sh`, lints (`statematch_lint.py`, `io_boundary_lint.py`, `ghost_fields_lint.py`, `port_diff2_lint.py`), negative controls, `fetch_<case>.sh` |
| `third_party/*.lock` | Pinned upstream revisions |
| `transpiler/`, `src/generated/`, `runtime/` | The tla-rs spec-to-code generator, its output, and the native runtime |

Each case's top theorem is `theorem_exec_<case>` (listed with its file in `README.md`).

## Verus Patterns

### Function Types
```rust
verus! {
    spec fn abstract_spec() -> bool;           // Pure mathematical (ghost)
    proof fn lemma_about_spec() { ... }        // Proof-only
    exec fn concrete_impl() { ... }            // Executable code
}
```

### Annotations
- `#[verifier(external)]` - Trusted FFI, not verified
- `#[verifier(external_body)]` - Implementation trusted, interface verified
- `#[verus::trusted]` - Mark entire module as trusted

### View Trait
Maps concrete types to ghost types for verification:
```rust
// struct@ syntax calls the view function
let ghost_replica = replica@;
```

### Triggers Workaround
For arithmetic in triggers, use extra variables:
```rust
// Instead of: forall|i: int| 0 <= i < len ==> f(i + 1)
// Use: forall|i: int, j: int| j == i + 1 && 0 <= i < len ==> f(j)
```

## The tla-rs layer

The repository grew out of tla-rs, a Rust implementation of the IronFleet framework for replicated state
machines. That layer is still here and still verified: `src/protocol/RSL/` and the other generated
protocols, `src/implementation/`, `src/services/`, `src/common/` (native I/O, `io_s.rs`), and the native
runtime in `runtime/`.

- Naming: `*_s.rs` spec modules, `*_i.rs` implementation modules; `L*` protocol types, `C*` concrete types.
- Build the native services with `scons`; run them as described in `docs/tla-rs-book.md`.
- `src/generated/` follows the generated-code policy at the top of this file.

## Known Issues

See `docs/dev/hacks.md` for Verus workarounds and `docs/dev/notes.md` for development notes.

- Verus spec functions cannot use mutable variables or iteration (use recursion).
- Verus maps/sets are infinite by default (need `.dom().finite()` bounds).
- Cannot add conditions on trait implementations (copy clauses as workaround).
- Proofs can be sensitive to context: a new postcondition on a widely used function can push an unrelated
  proof over the resource limit. Split the lemma or narrow the postcondition; do not raise the limit.
