// pub mod lock;
pub mod Jetpack; // recovery-layer single-process spec (R1 slice, Phase 51.1-51.8 + 51.13)
pub mod ChainReplication;
pub mod ConsensusSafety;
pub mod Corfu;
pub mod Gaios;
pub mod Om;
pub mod ReplicatedCommit;
pub mod SpecPaxos;
pub mod next_five_witnesses;
pub mod EPaxos;
pub mod Delta; // [DL0] the Delta Lake commit protocol, abstract (docs/ghost-log/delta-rs/roadmap.md)
pub mod Kademlia; // [K0] Kademlia node spec (docs/ghost-log/libp2p/roadmap.md)
pub mod LeaderElection;
pub mod Mako;
pub mod Mencius;
pub mod PBFT;
pub mod Paxos;
pub mod PrimaryBackup;
pub mod RSL;
pub mod Raft;
pub mod RaftTla; // tla-rs's Raft spec and proof (dynamic membership, reboots), kept apart from ours by the reflex merge (2026-12-12)
pub mod RaftOR; // [O0] openraft's copy of the Raft spec, proof and method layer (docs/ghost-log/openraft/roadmap.md §2)
pub mod TiKV; // [T0] the Percolator transaction spec of work/tikv-2pc (docs/ghost-log/tikv/roadmap.md)
pub mod Timely; // [D0] Timely progress tracking (docs/ghost-log/timely/roadmap.md)
pub mod TwoPhase;
pub mod Tiga;
pub mod CausalMesh;
pub mod VerticalPaxos;
pub mod common;
pub mod Tcp; // [N0] Abstract RFC 9293 endpoint spec (docs/ghost-log/smoltcp/roadmap.md §3).
pub mod Quic; // [Q0] Abstract RFC 9000 stream-layer spec (docs/ghost-log/quinn/roadmap.md §3).
pub mod Qdrant; // [QD1-3] Qdrant's cluster-metadata model (docs/ghost-log/qdrant/roadmap.md §3)
pub mod ghost_log_core; // [A14 T1] the protocol-independent ghost-log core (prototype)
pub mod ghost_log_certs; // [A14 T1] certificates as positions in the log, generic over the marks
pub mod ghost_log_wire; // [A14 T1] the send rule: queued wire messages are copies of recorded sends
pub mod ghost_log_outputs; // [A14 T1] outputs witnessed by segments
pub mod ghost_log_local; // [A14 T1] a protocol's log-shape conditions (wf, routing) and the segment views
pub mod ghost_log_node; // [A22] an open segment's permission and its certification (the operations are GLog's, ghost_log_handle)
pub mod ghost_log_handle; // [A21] ghost resources behind an interface: the sequential log (GLog) and any guarded resource (guarded_resource!)
pub mod ghost_log_stepwise; // [experiment] whole closed segments recorded event by event under a permission
pub mod ghost_log_segs; // [A14 T1] the segment-list encoding (libp2p-kad's), and its flattening to the entry stream
pub mod ghost_log_compose; // [A14 T6] the composition theorem for any protocol (Raft and Kademlia are its instances)
pub mod ghost_log_run; // [A18-1] the run theorem: a run meeting the per-packet contracts has a schedule the composition accepts
pub mod ghost_log_exec; // [A20-1] the run model: run_ok derived from per-call facts and P1-P3 (one call at a time, the network, the host)
pub mod ghost_log_io; // [A24] the I/O record and the I/O wrapper's contract: what crossed a node's boundary (sent_gains, recvd_gains)
pub mod ghost_log_crash; // [O13-1] the run model with restarts: what each call keeps, birth stamps, the exposure rule
pub mod ghost_log_bind; // [B] the output binding: an emitted output is witnessed by a record of the log (kad's queue, Timely's sends projection)
pub mod ghost_log_defer; // [X] deferred segments: an effect logged after the segments it preceded, when it commutes with them (kad's table maintenance)
pub mod ghost_log_tickets; // [T] tickets: one action per Close over interleaved records (the single-action-close experiment, generic)
pub mod ghost_log_tickets_split; // path_ok = GroupValid's shapes and LogLegal (the lemma the ticket modules broadcast)
pub mod ghost_log_group; // [O10] one closed group appended at once (openraft's segment.rs, generic)
pub mod ghost_log_tickets_bridge; // [O10-6] the sequential discipline as a ticket history (the bridge)
pub mod ghost_log_tickets_env; // [T-env] one open action with the environment's stutters between its effects, over the ticket library
// TLAPSBench has its own crate root, src/protocol/tlaps_bench_harness.rs.
// The separate tlaps-bench.yml workflow runs it weekly or on demand with
// scripts/verify_tlaps_bench_manual.sh (default rlimit, zero trigger notes).
// Keep this expensive benchmark out of the main crate so PR/push CI, daily
// verification, and the Verita entry point do not run it.
pub mod Pqsee;
// The kube-rs case lives in its own repository, mounted here as a submodule.
#[path = "../../cases/kube-rs-ported/src/protocol/Kube/mod.rs"]
pub mod Kube;
