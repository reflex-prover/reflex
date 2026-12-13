// `#[path]` traversal needs a real directory to start from (as scripts/bench/raftrs/ports/mod.rs).
#[path = "../../../../src/ports/tikv/mod.rs"]
pub mod tikv;
// [Verus 0.2026.12] the ports' shared table lemmas and trusted axioms
#[path = "../../../../src/ports/hash_wf.rs"]
pub mod hash_wf;
