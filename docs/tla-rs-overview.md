# tla-rs: IronFleet and AutoMan in Verus

This repository was `stonysystems/tla-rs` (the old address redirects here). This page lists what
tla-rs holds and preserves the code-generation and runtime workflow from its README.
The current project, ReFlex, focuses on [ghost-log refinement](ghost-log/README.md). Run the commands below
from the repository root; toolchain recipes and example results describe the tla-rs workflow, not a
verification result for all current ghost-log case studies.

`tla-rs` lets you write TLA-style distributed-system specifications in
Rust/[Verus](https://github.com/verus-lang/verus), then automatically derive executable Rust
implementations and the proof obligations connecting them to their specifications. It is
primarily a reimplementation of the systems and methodology described in two papers:

- [**IronFleet: Proving Practical Distributed Systems Correct**](https://doi.org/10.1145/2815400.2815428)
  ([code](https://github.com/microsoft/Ironclad/tree/main/ironfleet)) — the verified
  distributed-systems framework, refinement methodology, and Multi-Paxos replicated state
  machine on which this project is based.
- [**AutoMan: Facilitating Verified Distributed Systems Development Through Automatic Code
  Generation and Manual Optimizations**](https://doi.org/10.1145/3731569.3764822)
  ([code](https://github.com/stonysystems/automan)) — the workflow for generating executable
  implementations and their verification obligations from protocol specifications.

Both original systems use Dafny. This project re-expresses their core ideas in verified Rust:
IronFleet's specifications, proofs, and runtime structure are ported to Verus, while AutoMan's
specification-to-implementation workflow is reimplemented as a Rust/Verus transpiler.

The tla-rs tooling also includes additional distributed protocols, bidirectional
TLA+/Verus translation, source-first model checking, mutation-oriented code generation, and
a deployable native networking runtime.

## Examples and tools

Everything tla-rs held verifies in the same crate as ReFlex's cases: TLA-style specifications written
in Verus, proofs about them, and code generated from them.

| Example folder | Proof coverage |
|---|---|
| [RSL / Multi-Paxos](../src/protocol/RSL/) | Protocol-behavior refinement to an abstract replicated state machine. |
| [Raft (tla-rs)](../src/protocol/RaftTla/) | Committed-log refinement, agreement, and leader uniqueness, including reboots and joint consensus. Kept apart from ReFlex's Raft spec ([`src/protocol/Raft/`](../src/protocol/Raft/)), which the raft-rs, OpenRaft and Mako cases refine. |
| [EPaxos*](../src/protocol/EPaxos/star/) | Model safety, recovery, and abstract-history refinement; executable refinement remains open. |
| [CausalMesh](../src/protocol/CausalMesh/) | Two-round model: causal and session guarantees over arbitrary finite executions. |
| [Mako-v1](../src/protocol/Mako/) | Watermark safety and OCC serializability; composition is conditional and C++ refinement remains open. |
| [Consensus studies](non-bft-consensus/) | Chain Replication, Mencius, Jetpack, Om, Gaios, CORFU, Replicated Commit, and SpecPaxos: scoped safety/refinement proofs, with remaining obligations documented. |
| [Other protocols](../src/protocol/) | Paxos, PBFT, Primary-Backup, Vertical Paxos, Two-Phase Commit, and Bully election: action-level implementation contracts; proof depth varies. |
| [TLAPS-Bench](../src/protocol/TLAPSBench/) | Nine models: 38/47 invariants and 9/9 liveness goals proved; 6 goals refuted and 3 unresolved. |

Coverage is relative to each model's assumptions, not an end-to-end service guarantee.

Tools:

- [**Code generation**](../transpiler/): generate executable Rust and refinement contracts from
  supported, annotated Verus specifications; the output still needs verification.
- [**Lion runtime**](../runtime/): native Rust networking and protocol-server integration.
- [**TLA+ to tla-rs translator**](../transpiler/src/tla/): import supported TLA+ specifications as Verus
  models; translation alone is not a proof.

[*The tla-rs Book*](tla-rs-book.md) documents all of it: specifications, generation,
verification, model checking, TLA+ interchange and running services (Part I), and the transpiler's
internals and generated-code maintenance (Part II).

## Quick Start: From a Spec to a Program

Here is a complete counter transition written as a TLA-style relation in Verus
([`examples/quickstart/counter_spec.rs`](../examples/quickstart/counter_spec.rs)):

```rust
verus! {
    // @automan predicate(value: out)
    pub open spec fn LInit(value: int) -> bool {
        value == 0
    }

    // @automan predicate(value: in, value_: out)
    pub open spec fn LIncrement(value: int, value_: int) -> bool {
        value_ == value + 1
    }
}
```

The functions are relations: their signatures do not say which parameters are
known before execution. The `// @automan` directive above each function
declares that dataflow — `in` parameters are supplied to the generated
function, `out` parameters are what it must compute. Thus `LInit` generates a
zero-argument `CInit` returning the initial value, and `LIncrement` generates
`CIncrement(value)` returning the new value represented by `value_`. Bindings
are matched by parameter name, so renaming or reordering a parameter without
updating the directive is an error rather than a silent meaning change.

From the repository root, generate the executable functions, verify them, compile them, and
run the result:

```bash
cargo run --manifest-path transpiler/Cargo.toml -- \
  -i examples/quickstart/counter_spec.rs \
  -c examples/quickstart/counter_transpile.toml \
  -o examples/quickstart/counter_gen.rs

"$VERUS_PATH" --compile examples/quickstart/main.rs -o /tmp/tla-rs-counter
/tmp/tla-rs-counter
```

Inline directives are the default. As an alternative, the same modes can live
in a separate `.automan` sidecar file passed with `-a`, using positional
`+`/`-` markers — `LInit(-); LIncrement(+, -);` inside a `module counter_spec
{ ... }` block. The sidecar form predates the inline form and remains fully
supported; `migrate-inline` converts a sidecar into inline directives, and a
function annotated in both places must agree.

The generated `CInit` and `CIncrement` functions have `ensures` clauses tying their concrete
`i64` results back to `LInit` and `LIncrement`. The final output is:

```text
verification results:: 2 verified, 0 errors
Counter: 0 -> 1
```

All source (with its inline annotations), configuration, generated code, and runner files are in
[`examples/quickstart/`](../examples/quickstart/). CI regenerates the code, rejects proof shortcuts,
and verifies, compiles, and runs this example.

## What is included

- Ten distributed protocols: RSL (Multi-Paxos), Single-Decree Paxos, Raft, EPaxos,
  PBFT, Chain Replication, Primary-Backup, Vertical Paxos, Two-Phase Commit, and
  Bully leader election.
- A spec-to-executable transpiler that generates Rust implementations and Verus
  refinement contracts.
- TLA+/Verus translation, bounded model checking, and a deployable native networking runtime.

## Requirements

Use the latest stable Verus release and the Rust toolchain it was built with, installed as the
[quick start](quickstart.md) does; `scons` adds the `--cfg` flags that release needs (`scripts/verus_cfg.sh`).
The release tla-rs pinned, 0.2026.08.02.b677dd5, no longer compiles the crate.

Ubuntu 24.04 or newer — the Verus release binaries link against glibc 2.39. On an older
distribution, build Verus from source instead.

```bash
# rustup — must be rustup, not just a matching rustc: the verus launcher shells out to it
curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh -s -- -y

# Verus: the latest stable release, and the Rust toolchain it was built with (as in docs/quickstart.md)
V=$(curl -fsSLI -o /dev/null -w '%{url_effective}' https://github.com/verus-lang/verus/releases/latest) && V=${V##*/} &&
curl -fL -o "$HOME/verus-$V-x86-linux.zip" "https://github.com/verus-lang/verus/releases/download/release/$V/verus-$V-x86-linux.zip" &&
unzip -qo "$HOME/verus-$V-x86-linux.zip" -d "$HOME" && rm "$HOME/verus-$V-x86-linux.zip" &&
rustup toolchain install "$(sed -n 's/.*"toolchain": *"\([^" ]*\).*/\1/p' "$HOME/verus-x86-linux/version.json")" &&
export VERUS_PATH="$HOME/verus-x86-linux/verus" && "$VERUS_PATH" --version

sudo apt install scons          # `pip install scons` is blocked by PEP 668 on 24.04
```

.NET 6.0 SDK is needed only to build and run the services, not to verify.
See [*The tla-rs Book*](tla-rs-book.md), Chapters 2 and 16, for complete
installation and development-environment guidance.

## Verify and build

```bash
# Verify the Rust/Verus crate and build the native services
scons --verus-path="$VERUS_PATH"

# Build the services only, reusing an existing protocol library
scons --skip-verus
```

The SCons command verifies and compiles the main Rust/Verus crate. Separate case-study crates and
standalone experiments need their own commands. Results depend on the checked-out revision and
toolchain; consult the corresponding CI run or reproduction record. Verification remains relative to
declared trusted boundaries. Appendix F of the book documents the tla-rs boundaries and proof escapes.

## Running a service

After building, generate a three-node RSL configuration:

```bash
dotnet bin/CreateIronServiceCerts.dll \
  outputdir=certs name=MyCounter type=IronRSL \
  addr1=127.0.0.1 port1=4001 \
  addr2=127.0.0.1 port2=4002 \
  addr3=127.0.0.1 port3=4003
```

Set `LD_LIBRARY_PATH="$PWD"`, then start one UDP server per node using the generated
service file and corresponding private-key file:

```bash
dotnet bin/IronRSLServerUDP.dll \
  certs/MyCounter.IronRSL.service.txt \
  certs/MyCounter.IronRSL.server1.private.txt
```

Run a client from another terminal:

```bash
dotnet bin/IronRSLClientUDP.dll \
  ip1=127.0.0.1 port1=4001 \
  ip2=127.0.0.1 port2=4002 \
  ip3=127.0.0.1 port3=4003 \
  nthreads=4 duration=10
```

The other protocols use the shared `IronProtocolServer.dll`; Raft, Primary-Backup,
PBFT, and EPaxos also have workload support through `scripts/bench_generic.sh`.
Chapter 10 of the book contains the complete service recipes.

## Performance

Generated transitions support functional state updates with selective `Arc` sharing
and opt-in mutable-receiver lowering for eligible hot paths. RSL uses mutable lowering
for selected actions, avoiding unnecessary whole-state reconstruction while preserving
the same Verus postconditions.

This repository does not currently publish an RSL-versus-IronFleet or
generated-versus-hand-tuned speedup: the available historical measurements are not a
controlled, reproducible comparison. The benchmark requirements and runtime profiling
workflow are documented in [Chapter 25 of the book](tla-rs-book.md) and the
[generated-code performance record](../transpiler/docs/EFFICIENT_EMIT.md).

## Documentation

[*The tla-rs Book*](tla-rs-book.md) is the primary documentation:

- Part I is the user guide: specifications, generation, verification, model checking,
  TLA+ interchange, and running services.
- Part II is the developer guide: architecture, trust boundaries, transpiler internals,
  generated-code maintenance, testing, and releases.
- The appendices contain the CLI, annotation, configuration, support, evidence, and
  proof-pattern references.

Capability claims tied directly to tests remain in
[`docs/dev/model_checker_status.md`](dev/model_checker_status.md), while
[`docs/dev/clean_tla_subset.md`](dev/clean_tla_subset.md) defines the normative clean-TLA
projection contract. RSL's trusted, proved hand-written, and unsupported generated paths
are classified in [`docs/dev/rsl-skip-functions.md`](dev/rsl-skip-functions.md).

## Contributing

Do not hand-edit files under `src/generated/`. Change the protocol source, its `// @automan`
annotations, the configuration, or the transpiler, then regenerate. Follow [AGENTS.md](../AGENTS.md)
for the current project rules. The book's developer guide describes the tla-rs workflow, and
[TODO.md](../TODO.md) records its development history and open work.

## Attribution and license

Parts of the native I/O, Verus utilities, marshalling, and FFI were adapted
from [IronKV](https://github.com/verus-lang/verified-ironkv). The transpiler reimplements
the [AutoMan](https://github.com/stonysystems/automan) workflow for Rust and Verus.

Licensed under the [MIT License](../LICENSE).
