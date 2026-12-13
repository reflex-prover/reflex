// `#[path]` traversal needs a real directory to start from (`..` through a
// non-existent inline-module directory fails at the OS level), hence this file.
#[path = "../../../../src/ports/raftrs/mod.rs"]
pub mod raftrs;
// [Verus 0.2026.12] the ports' shared table lemmas and trusted axioms
#[path = "../../../../src/ports/hash_wf.rs"]
pub mod hash_wf;
