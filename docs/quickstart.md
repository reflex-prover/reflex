# Quick start

This page shows how to check the proofs in this repository and how to have an agent verify a system
of your own.

## Check the proofs

We test on x86-64 Linux. You need:

- Verus `0.2026.12.20.7c69201` with Rust `1.100.1`. The numbers below were measured with this version.
  Use a stable release, as below: Verus keeps only its newest rolling build, so a link to an older one stops working.
  With this release and later ones, pass `--cfg vstd_hash_wf` as the commands below do: it tells the crate
  that the standard library's specifications track hash-table well-formedness
  (`scripts/verus_cfg.sh "$VERUS_BIN"` prints the flag for whichever Verus you have).
- Python 3 for the scripts. `scons` and .NET 6 are needed only for the full CI build.

```bash
git clone https://github.com/reflex-prover/reflex.git && cd reflex

# Verus: a release binary and its matching Rust toolchain
V=0.2026.12.20.7c69201
curl -fLO https://github.com/verus-lang/verus/releases/download/release/$V/verus-$V-x86-linux.zip
unzip -q verus-$V-x86-linux.zip -d "$HOME" && rustup toolchain install 1.100.1
export VERUS_BIN="$HOME/verus-x86-linux/verus"
```

**1. Check a small example** (a toy append service with batching, compaction and recovery):

```bash
"$VERUS_BIN" --cfg vstd_hash_wf --crate-type=lib src/lib.rs \
  --verify-only-module examples::ghost_log_toy::model \
  --verify-only-module examples::ghost_log_toy::image \
  --verify-only-module examples::ghost_log_toy::server \
  --verify-only-module examples::ghost_log_toy::path
# verification results:: 35 verified, 0 errors
```

This takes a few minutes, most of which Verus spends loading the crate.

**2. Check one case's top theorem** (OpenRaft, about six minutes):

```bash
"$VERUS_BIN" --cfg vstd_hash_wf --crate-type=dylib src/lib.rs --verify-module ports::openraft_exec_bridge
# verification results:: 39 verified, 0 errors
```

**3. Check everything** (the library, every spec and safety proof, every case):

```bash
"$VERUS_BIN" --cfg vstd_hash_wf --crate-type=dylib src/lib.rs
# verification results:: 13489 verified, 0 errors     (about 12 minutes on a 64-core server)
```

`scripts/ci_local.sh` runs the full CI locally: formatting, transpiler tests, lints, verification,
and drift checks.

## Verify your own system with an AI agent

Open a clone of this repository in a coding agent (Claude Code, Codex, or similar) and give it this
prompt with the blanks filled in:

```text
Read docs/ghost-log/agent-playbook.md and follow it phase by phase to verify this system
with the ReFlex framework in this repository:

  System:     <name and repository URL>
  Component:  <crate, module or files that hold the protocol logic>
  Revision:   <commit hash or release tag>
  Property:   <what must hold, in one or two sentences>
  Spec:       <an RFC, a TLA+ model or a paper; or "write one and show it to me">
  Verus:      <absolute path to the verus binary>

Work from Phase 0 to Phase 8. At the end of each phase, run the phase's check and commit.
Ask me only at the points the playbook lists. You are done when the top theorem
theorem_exec_<case> verifies, the whole crate verifies with 0 errors, the negative
controls are all rejected, and the final report is written.
```

The table lists what the agent does in each phase and a finished case it can copy from.

| Phase | Work | Output | Copy from |
|---|---|---|---|
| 1 | State the claim, pin upstream | `docs/ghost-log/<case>/README.md`, `third_party/<case>.lock` | [raft-rs gate](ghost-log/raftrs/gate.md) |
| 2 | Write the spec, prove its safety | `src/protocol/<Proto>/` | [Quic](../src/protocol/Quic/), [Delta](../src/protocol/Delta/) |
| 3 | Port the code, logic unchanged | `src/ports/<case>/`, `port-audit.md` | [quinn port audit](ghost-log/quinn/port-audit.md) |
| 4 | StateMatch: the log behind a handle, view = replay | coupling module, `coupling.md` | [delta-rs writer](../src/ports/deltars/coupling/writer.rs) |
| 5 | Record effects under permissions | instrumented entry points | [raft-rs](../src/ports/raftrs/raft.rs), [OpenRaft tickets](../src/ports/openraft/coupling/tickets.rs) |
| 6 | Wrap sends and receipts, prove IOMatch | send interfaces, I/O records | [quinn](../src/ports/quinn/connection/streams/state.rs) |
| 7 | Compose to the top theorem | `theorem_exec_<case>` | [quinn exec_bridge](../src/ports/quinn/connection/streams/exec_bridge.rs) |
| 8 | Negative controls, whole-crate run, report | scripts, `verification-summary.md` | [delta-rs controls](../scripts/deltars/negative_controls.py) |

Your part is to confirm the component and the properties (Phase 1), review the spec (Phase 2),
decide what to do about any bug the agent reports, and review the trusted contracts at the end. The
[verification guide](ghost-log/verification-guide.md) covers each step in depth, and you can also
follow it to do the work by hand.

Results depend on the model, so use a strong one. When the agent says it is done, check the
verifier's output and the negative controls yourself; the agent's summary can be wrong.
