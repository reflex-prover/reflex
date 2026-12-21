<h1 align="center"><img src="https://github.com/reflex-prover/reflex-prover.github.io/raw/main/assets/icon/favicon.ico" width="50" align="center"> ReFlex <br> Verify real-world distributed systems, fast and cheap.</h1>

<p align="center">
  <a href="https://reflex-prover.github.io/">
    <img src="https://img.shields.io/badge/website-reflex--prover.github.io-2ea44f.svg" alt="Website">
  </a>
  <a href="https://arxiv.org/pdf/2612.17672">
    <img src="https://img.shields.io/badge/arXiv-2612.17672-blue.svg" alt="arXiv 2612.17672">
  </a>
  <a href="https://github.com/reflex-prover/reflex/actions/workflows/ci.yml">
    <img src="https://github.com/reflex-prover/reflex/actions/workflows/ci.yml/badge.svg?branch=main" alt="CI">
  </a>
  <a href="https://github.com/reflex-prover/reflex/actions/workflows/verus.yml">
    <img src="https://github.com/reflex-prover/reflex/actions/workflows/verus.yml/badge.svg?branch=main" alt="Verus">
  </a>
  <a href="LICENSE">
    <img src="https://img.shields.io/badge/license-MIT-blue.svg" alt="License: MIT">
  </a>
</p>

<p align="center">
  <a href="https://reflex-prover.github.io/#demo">Demo</a> ·
  <a href="docs/quickstart.md">Quick start</a> ·
  <a href="docs/verified-systems.md">Verified systems</a> ·
  <a href="docs/overview.md">Documentation</a>
</p>

ReFlex defines a flexible refinement structure that connects real-world distributed systems code
to a formal spec. With it, AI agents can formally prove that the systems you already run
are correct, without rewriting them.
* ReFlex makes formal proofs **auditable**. Only 2.2% of the proof needs a human to review (thanks to the refinement structure). 
* ReFlex is **efficient**. Verifying real-world systems takes a few hours with one Claude subscription.

The original nine projects in [Verified Systems](#verified-systems) had these results.
* Bugs found: 72 (53 were unknown)
* Token cost: one person with one Claude subscription, 8 to 42 hours per system
* Human effort: Review 2.2% of the proof

We keep a [list of verified systems](docs/verified-systems.md), together
with the bugs ReFlex found.

If you use ReFlex to verify your systems, let us know, or send a pull request that
[adds your system to the list](docs/verified-systems.md#add-your-system)!
We would love to help and hear your experience!

## Demo

We recorded a Claude Code session that uses ReFlex to verify OpenRaft's
replication stream. Verus rejects the proof because of a race in OpenRaft
([#2245](https://github.com/databendlabs/openraft/issues/2245)), in which a follower could apply an
entry that the cluster had already overwritten. The agent fixed the code and proved the fixed
version.

[![A Claude Code session in which ReFlex verifies OpenRaft's replication stream and finds a bug](docs/assets/openraft-demo.gif)](https://reflex-prover.github.io/#demo)

## Verified Systems

| System | Component | Spec and properties |
|---|---|---|
| [raft-rs](https://github.com/tikv/raft-rs) | Raft core: elections, replication, membership, snapshots, restart | Raft; safety and read output |
| [OpenRaft](https://github.com/databendlabs/openraft) | Engine and RaftCore | Raft (OpenRaft variant); safety and read output |
| [TiKV](https://github.com/tikv/tikv) | Transaction layer: MVCC, commands, latches, scheduler | Percolator; atomicity and snapshot isolation |
| [smoltcp](https://github.com/smoltcp-rs/smoltcp) | TCP socket | RFC 9293 endpoint; robustness to any peer, byte-stream safety |
| [rust-libp2p](https://github.com/libp2p/rust-libp2p) | Kademlia: routing, lookups, records, providers | Kademlia; lookup and record properties |
| [Timely Dataflow](https://github.com/TimelyDataflow/timely-dataflow) | Progress tracking | Combined progress model; frontier safety |
| [quinn](https://github.com/quinn-rs/quinn) | quinn-proto stream layer and flow control | RFC 9000 streams |
| [delta-rs](https://github.com/delta-io/delta-rs) | Commit loop and conflict checker | Delta Lake commit protocol |
| [Qdrant](https://github.com/qdrant/qdrant) | ConsensusStateMachine (cluster metadata) | Metadata operations and the crash rule |
| [PQSee](https://github.com/ncsa/pqsee) | [Corrected pqsee-rs capture port](docs/ghost-log/pqsee/verification-summary.md) | Passive TCP delivery, TLS framing and errors, QUIC CRYPTO overlap and first-handshake output |
| [kube-rs](https://github.com/kube-rs/kube) | [Corrected watcher, watch decoding and reflector port](https://github.com/reflex-prover/kube-rs-ported/blob/main/docs/ghost-log/kube/README.md) | Atomic snapshot replacement, interrupted relists, ordered watch updates and deletions, no event lost to a line the client cannot decode |

This [document](docs/verified-systems.md) provides detailed information of the verification results.


## Try It Out!

### Feeling lucky?

Give this prompt to a coding agent (Claude Code, Codex or similar):

```text
Clone https://github.com/reflex-prover/reflex and install Verus as its docs/quickstart.md says.
Then read docs/ghost-log/agent-playbook.md and follow it phase by phase to verify <component>
of <my system's repository URL> with ReFlex.
```

The [quick start](docs/quickstart.md#verify-your-own-system-with-an-ai-agent) has a longer prompt
that also gives the property, the specification and the upstream revision, and it explains which
parts you need to review yourself.

### Check a proof

Use [Verus](https://github.com/verus-lang/verus/releases) ([Quick Start](docs/quickstart.md) gives the version we use). 
The following command checks the top theorem of the OpenRaft demo.

```bash
git clone https://github.com/reflex-prover/reflex.git && cd reflex
verus --cfg vstd_hash_wf --crate-type=dylib src/lib.rs --verify-module ports::openraft_exec_bridge
# verification results:: 39 verified, 0 errors
```

## Learn More

- [Our paper](https://arxiv.org/pdf/2612.17672) documents the approach.
- [Overview](docs/overview.md) explains how ReFlex works, what you need to review, and what
  the proofs do not cover.
- [Verification Guide](docs/ghost-log/verification-guide.md) and
  [Agent Playbook](docs/ghost-log/agent-playbook.md) walk through the process of verifying a new system.
- [CONTRIBUTING.md](CONTRIBUTING.md) explains how to contribute.
<!-- - This repository used to be tla-rs. Its specifications, examples and spec-to-code tools are
  described in the [tla-rs overview](docs/tla-rs-overview.md).
-->

<!--
## Citation

```bibtex
@misc{zhang2026reflex,
  title         = {{ReFlex}: Verifying Real-World Distributed Systems in {Rust} through Refinement},
  author        = {Zhang, Zihao and Yang, Zeyu and Chowdhury, Omar and Xu, Tianyin and Mu, Shuai},
  year          = {2026},
  archivePrefix = {arXiv},
  primaryClass  = {cs.DC}
}
```
-->

## License

[MIT](LICENSE). Imported source files keep their own notices.
