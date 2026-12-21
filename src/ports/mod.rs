//! Ports of existing implementations onto the ghost-log method (stage 2).

/// Hash tables under Verus 0.2026.12: a well-formed table of value-equal keys satisfies vstd's table invariant.
pub mod hash_wf;
pub mod raftrs;
/// [D1] The Timely progress-tracking port (docs/ghost-log/timely/roadmap.md).
pub mod timely;
/// [N1] The smoltcp TCP socket port (docs/ghost-log/smoltcp/roadmap.md).
pub mod smoltcp;
/// [Q1] The quinn-proto stream-layer port (docs/ghost-log/quinn/roadmap.md).
pub mod quinn;
/// [O1] The openraft port (docs/ghost-log/openraft/roadmap.md).
pub mod openraft;
/// Closest-peer lookup scan coupled to an erased write log.
pub mod kad; // [K1] rust-libp2p protocols/kad, unmodified upstream (docs/ghost-log/libp2p/port-audit.md)
/// [T0] The TiKV transaction-layer port (docs/ghost-log/tikv/roadmap.md).
pub mod tikv;
/// [DL1] The delta-rs commit path: conflict checker, commit loop, committer (docs/ghost-log/delta-rs/port-audit.md).
pub mod deltars;
/// [QD1-4] The Qdrant ConsensusStateMachine port (docs/ghost-log/qdrant/roadmap.md).
pub mod qdrant;
/// [A4] raft-rs port -> composition-theorem certificate (verification-only; see file).
#[path = "raftrs/compose_bridge.rs"]
pub mod raftrs_compose_bridge;
/// [B45, M5] raft-rs with crashes: the composition of crashing nodes (verification-only; see file).
#[path = "raftrs/crash_run.rs"]
pub mod raftrs_crash_run;
/// [B45, M5-4] raft-rs with crashes: the run, folded by hand (verification-only; see file).
#[path = "raftrs/crash_fold.rs"]
pub mod raftrs_crash_fold;
/// [B45, M5-4] raft-rs with crashes: the fold's invariant and the induction (verification-only; see file).
#[path = "raftrs/crash_induct.rs"]
pub mod raftrs_crash_induct;
#[path = "raftrs/exec_bridge.rs"]
pub mod raftrs_exec_bridge; // [A20-3] raft-rs as an instance of the run model
#[path = "raftrs/app_bridge.rs"]
pub mod raftrs_app_bridge; // [A26-1] what the nodes deliver to their applications agrees
/// [O5] openraft port -> composition-theorem certificate (verification-only; see file).
#[path = "openraft/compose_bridge.rs"]
pub mod openraft_compose_bridge;
#[path = "smoltcp/exec_bridge.rs"]
pub mod smoltcp_exec_bridge; // [A20-8] smoltcp as an instance of the run model
#[path = "kad/exec_bridge.rs"]
pub mod kad_exec_bridge; // [A20-8] libp2p-kad as an instance of the run model
#[path = "openraft/exec_bridge.rs"]
pub mod openraft_exec_bridge; // [A20-7] openraft as an instance of the run model
pub mod pqsee;
// The kube-rs case lives in its own repository, mounted here as a submodule.
#[path = "../../cases/kube-rs-ported/src/ports/kube/mod.rs"]
pub mod kube;
