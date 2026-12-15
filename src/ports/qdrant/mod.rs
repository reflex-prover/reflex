//! [QD1-4] The Qdrant `ConsensusStateMachine` port (docs/ghost-log/qdrant/roadmap.md, port-audit.md).
pub mod deps; // the types the core reads from other crates (copied or opaque)
pub mod support_specs; // trusted support: std behaviour, library helpers, key model
pub mod iter_chains; // [QD18] Qdrant's iterator chains as verified loops
pub mod ops; // the operations the CSM plans (collection_meta_ops.rs, ConsensusOperations)
pub mod csm; // lib/storage/src/content_manager/consensus_state_machine
pub mod couple; // [QD3] the view to the cluster-metadata model, the slice's gate, shared lemmas
pub mod reshard; // [QD12-3] resharding: the operations, the premises, the shared lemmas
pub mod replay; // [QD4-2] P1 at the code: Qdrant's replay property test, verified
pub mod replay_rs; // [QD17] P1 for the resharding operations: the same test, by the plans' trajectories
pub mod wide; // [QD17-5] P1 with moves registered, in one form for the host
pub mod keys; // [QD19] shard keys and peers: the operations' readings, premises and lemmas
pub mod agree; // [QD5c-3] P3: the plans' determinism on the compared part
pub mod host; // [QD5a] the host's driver of the CSM (consensus_manager/state_machine.rs), C1

/// [QT7] The `log` macros as no-ops: Qdrant's `log::debug!`, `log::warn!`, `log::error!` and the rest keep their call
/// sites; the crate has no `log`.
pub mod log {
    macro_rules! qdrant_log_noop {
        ($($t:tt)*) => {};
    }
    pub(crate) use qdrant_log_noop as debug;
    pub(crate) use qdrant_log_noop as error;
    pub(crate) use qdrant_log_noop as info;
    pub(crate) use qdrant_log_noop as trace;
    pub(crate) use qdrant_log_noop as warn;
}
