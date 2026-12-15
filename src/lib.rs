#![feature(proc_macro_hygiene)]
#![allow(unused_imports)]
#![allow(unused_attributes)]
// The raft-rs port (src/ports/raftrs/shims.rs) states a vstd-style spec for
// `Vec::capacity`, whose signature names the allocator type parameter.
#![feature(allocator_api)]
#![feature(sized_hierarchy)] // [Verus 0.2026.12] `AsRef`, declared to the verifier in src/ports/kad/shims/std_specs.rs, is bounded by `PointeeSized`
#![feature(min_specialization)] // [T1a] TiKV's error conversions (`default fn from`, src/ports/tikv)
// [T-slice] TiKV matches errors through boxes with `deref!` patterns (src/ports/tikv/storage/txn; `box` patterns upstream, which rustc 1.100
// removed); Verus enables `deref_patterns` itself
// Logical/concrete identifiers retain their correspondence with the verified specs.
#![allow(non_snake_case)]
#![verifier::deprecated_postcondition_mut_ref_style(true)]
// [A19] raft-rs's step template (`step_contract!`, src/ports/raftrs/raw_node.rs) walks a method's contract one
// token tree per expansion; the longest contract (`RawNode::ready`) needs more than the default 128 levels.
#![recursion_limit = "512"]
#![verus::trusted]
use vstd::prelude::*;

mod common;
mod examples;
mod generated;
mod implementation;
mod ports;
mod protocol;
mod services;
mod verus_extra;
mod native_runtime;

pub use common::native::io_s::WirePacket;
pub use native_runtime::{NativeReplica, RslParameters};
