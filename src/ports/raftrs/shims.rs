//! Dependency shims for the raft-rs port (audit doc §2, classes T1/T9).
//!
//! raft-rs pulls in `slog`, `rand`, `fail`, `raft-proto`, `fxhash`,
//! `getset`, `thiserror`, `bytes` and `itertools`. The verified crate is
//! std-only, so each is replaced here by the smallest surface the ported
//! sources actually touch, keeping every call site verbatim. Import lines
//! are re-anchored to this module by scripts/port_seed.py (counted per
//! file in the ledger); nothing else changes.
//!
//! - `slog`: `Logger` is a unit value; the logging macros expand to
//!   nothing (T1: 87 call sites / 501 lines stay in place, dead).
//! - `rand`: `rng().random_range(a..b)` is a process-global xorshift --
//!   any value in the range is admissible (election-timeout jitter).
//! - `fail`: `fail_point!` expands to nothing.
//! - `raft_proto`: re-exports `eraftpb` and its helpers.

use vstd::prelude::*;
use vstd::std_specs::cmp::PartialEqSpec; // `eq_spec` in the borrowed-key specifications (Verus 0.2026.12)

// ---------------------------------------------------------------------
// Verified-region shims (A2). raft-rs calls a few std items that vstd does
// not model. Where the result is irrelevant to correctness the spec is
// assumed with no postcondition (`capacity`: an allocation hint that only
// steers reserve/free branches); where it matters, a small exec function
// with the obvious contract replaces the std generic (`cmp::min/max`,
// which vstd has no spec for). Import lines are re-anchored by
// scripts/port_seed.py; bodies stay verbatim.
// ---------------------------------------------------------------------
verus! {


broadcast use crate::ports::hash_wf::group_tables_wf; // [trusted, Verus 0.2026.12] see ports/hash_wf.rs
/// The panic escape hatch for code inside `verus!`. raft-rs's panics
/// (`fatal!`, `assert!`, `unreachable!`, ...) keep their runtime meaning --
/// the process aborts -- but Verus does not support `panic!`, so every one
/// of them routes through this trusted function. [0b-0, 2026-09-22] It now
/// carries `requires false` (the shape of vstd's `unreached`): reaching an
/// abort inside the verified region is a proof failure, so every panic path
/// in the gate must be proven unreachable (`-> !` as vstd's `__call_panic`).
#[verifier::external_body]
pub fn abort(msg: &str) -> !
    requires false,
{
    // `std::` explicitly: mod.rs shadows `panic!` for the whole port.
    std::panic!("raft-rs fatal: {}", msg)
}

/// [0b-0] The one deliberately trusted abort left: raft-rs's `debug_assert`s
/// about `Vec` *capacity* (its inflight-buffer memory tuning). vstd models a
/// Vec's capacity only as `len <= capacity`, so "capacity is 0 after
/// `vec![]`" is not statable, let alone provable. Debug-only in raft-rs;
/// two call sites (tracker/inflights.rs), counted in the ledger.
#[verifier::external_body]
pub fn abort_alloc(msg: &str) -> ! {
    std::panic!("raft-rs fatal (allocator bookkeeping): {}", msg)
}

/// `Vec::shrink_to` has no vstd spec; it never changes the contents.
pub assume_specification<T, A: core::alloc::Allocator>[Vec::<T, A>::shrink_to](v: &mut Vec<T, A>, min_capacity: usize)
    ensures v@ == old(v)@;

/// `Vec::capacity` has no vstd spec; raft-rs reads it only as "is the
/// buffer allocated" (Inflights' lazy allocation). Unspecified result.
pub assume_specification<T, A: core::alloc::Allocator>[Vec::<T, A>::capacity](v: &Vec<T, A>) -> (r: usize)
    ensures v.len() <= r;

/// `HashMap::get_mut`, which vstd does not specify. Modelled on vstd's `get` (0.2026.12: a borrowed key finds the
/// stored key it is `eq_spec` to, under the map's well-formedness) and on vstd's `Vec::index_mut`: the returned
/// reference starts at the stored value and the map ends up holding whatever the caller left in it. Changing a value
/// moves no key, so well-formedness is kept.
#[verifier::deprecated_postcondition_mut_ref_style(false)]
pub assume_specification<
    'a,
    Key: core::borrow::Borrow<Q> + core::hash::Hash + Eq,
    Value,
    S: core::hash::BuildHasher,
    A: core::alloc::Allocator,
    Q: core::hash::Hash + Eq + ?Sized,
>[ std::collections::HashMap::<Key, Value, S, A>::get_mut::<Q> ](
    m: &'a mut std::collections::HashMap<Key, Value, S, A>, k: &Q,
) -> (result: Option<&'a mut Value>)
    requires
        vstd::std_specs::hash::borrowed_key_hashing_matches::<Key, Q>(),
    ensures
        vstd::std_specs::hash::hash_map_wf(old(m)) ==> vstd::std_specs::hash::hash_map_wf(final(m)),
        ({
            &&& vstd::std_specs::hash::obeys_key_model::<Key>()
            &&& vstd::std_specs::hash::obeys_key_model::<Q>()
            &&& vstd::std_specs::hash::builds_valid_hashers::<S>()
            &&& <Key as vstd::std_specs::borrow::BorrowSpec<Q>>::obeys_borrow_spec()
            &&& vstd::std_specs::hash::hash_map_inv(old(m))
        }) ==> match result {
            Some(v) => get_mut_found::<Key, Value, Q>(old(m)@, k, *v, *final(v), final(m)@),
            None => get_mut_absent::<Key, Value, Q>(old(m)@, k) && final(m)@ == old(m)@,
        },
;

/// `get_mut` found `k`: some stored key `k` is `eq_spec` to held `v0`, and the map now holds `v1` there.
pub open spec fn get_mut_found<Key: core::borrow::Borrow<Q>, Value, Q: PartialEq + ?Sized>(
    old_m: Map<Key, Value>, k: &Q, v0: Value, v1: Value, new_m: Map<Key, Value>,
) -> bool {
    exists|key: Key| {
        &&& #[trigger] old_m.contains_key(key)
        &&& k.eq_spec(<Key as vstd::std_specs::borrow::BorrowSpec<Q>>::borrow_spec(&key))
        &&& old_m[key] == v0
        &&& new_m == old_m.insert(key, v1)
    }
}

/// `get_mut` did not find `k`: no stored key is `eq_spec` to it.
pub open spec fn get_mut_absent<Key: core::borrow::Borrow<Q>, Value, Q: PartialEq + ?Sized>(
    old_m: Map<Key, Value>, k: &Q,
) -> bool {
    forall|key: Key| #[trigger] old_m.contains_key(key)
        ==> !k.eq_spec(<Key as vstd::std_specs::borrow::BorrowSpec<Q>>::borrow_spec(&key))
}

/// For a key type whose `==` is identity (vstd's `obeys_concrete_eq`), `get_mut` found the key itself.
pub broadcast proof fn lemma_get_mut_found_key<Key: PartialEq, Value>(
    old_m: Map<Key, Value>, k: &Key, v0: Value, v1: Value, new_m: Map<Key, Value>,
)
    requires
        vstd::laws_eq::obeys_concrete_eq::<Key>(),
        #[trigger] get_mut_found::<Key, Value, Key>(old_m, k, v0, v1, new_m),
    ensures
        old_m.contains_key(*k) && old_m[*k] == v0 && new_m == old_m.insert(*k, v1),
{
    reveal(vstd::laws_eq::obeys_concrete_eq);
}

/// For a key type whose `==` is identity, `get_mut` found nothing: the key is not stored.
pub broadcast proof fn lemma_get_mut_absent_key<Key: PartialEq, Value>(old_m: Map<Key, Value>, k: &Key)
    requires
        vstd::laws_eq::obeys_concrete_eq::<Key>(),
        #[trigger] get_mut_absent::<Key, Value, Key>(old_m, k),
    ensures
        !old_m.contains_key(*k),
{
    reveal(vstd::laws_eq::obeys_concrete_eq);
    if old_m.contains_key(*k) {
        assert(!k.eq_spec(k));
    }
}

pub broadcast group group_get_mut {
    lemma_get_mut_found_key,
    lemma_get_mut_absent_key,
}

/// The key a borrowed `&Q` denotes; pinned to identity when `Key == Q`
/// (the only case the port uses: `u64` keys).
pub uninterp spec fn key_of<Key, Q: ?Sized>(k: &Q) -> Key;

pub broadcast proof fn axiom_key_of<Q>(k: &Q)
    ensures #[trigger] key_of::<Q, Q>(k) == *k,
{
    admit();
}

/// [port, T7] `Vec<u8>` obeys vstd's hash-table key model: its hash is
/// deterministic, its `==` and `clone` go by the bytes -- what vstd asks a
/// user of a non-primitive key type to state (`obeys_key_model`'s docs).
/// `ReadOnly` keys its pending reads by their context bytes (A8).
pub broadcast proof fn axiom_vec_u8_obeys_key_model()
    ensures #[trigger] vstd::std_specs::hash::obeys_key_model::<Vec<u8>>(),
{
    admit();
}

/// [port, T7] The key model's second clause, spelled out for `Vec<u8>`: two
/// byte vectors are the same key iff their bytes agree (`==` on `Vec<u8>` is
/// by contents, and the key model says identity is `==`).
pub proof fn lemma_vec_u8_same_key(a: Vec<u8>, b: Vec<u8>)
    requires a@ == b@,
    ensures a == b,
{
    admit();
}

/// A fresh copy of a hash set of ids (T3: `HashSet::clone` has no vstd
/// spec). Trusted one-liner.
#[verifier::external_body]
pub fn clone_id_set(s: &std::collections::HashSet<u64, fx::FxBuildHasher>) -> (out: std::collections::HashSet<u64, fx::FxBuildHasher>)
    ensures out@ == s@,
{
    s.clone()
}

/// Snapshot of a map's keys (for `iter_mut` loops rewritten as key snapshot
/// + `get_mut`, T3) and of a set's elements (`iter().cloned().collect()`).
/// Trusted three-line loops; A3 may replace the bodies with proofs.
#[verifier::external_body]
pub fn keys_of<V, S: core::hash::BuildHasher>(m: &std::collections::HashMap<u64, V, S>) -> (out: Vec<u64>)
    ensures out@.to_set() == m@.dom(), out@.no_duplicates(), out.len() == m@.dom().len(),
{
    let mut out = Vec::with_capacity(m.len());
    for k in m.keys() { out.push(*k); }
    out
}

#[verifier::external_body]
pub fn set_to_vec<S: core::hash::BuildHasher>(s: &std::collections::HashSet<u64, S>) -> (out: Vec<u64>)
    ensures out@.to_set() == s@, out@.no_duplicates(), out.len() == s@.len(),
{
    let mut out = Vec::with_capacity(s.len());
    for k in s.iter() { out.push(*k); }
    out
}

/// `v.drain(..n)` (T3: `Vec::drain` has no vstd spec; A16). Trusted one-liner: the first `n`
/// elements are dropped, the rest keep their order.
#[verifier::external_body]
pub fn vec_drain_front<T>(v: &mut Vec<T>, n: usize)
    requires n <= old(v).len(),
    ensures v@ == old(v)@.skip(n as int),
{
    v.drain(..n);
}

/// `core::mem::take(v)` for a Vec (T3: `mem::take` is outside the subset). Trusted one-liner.
#[verifier::external_body]
pub fn take_vec<T>(v: &mut Vec<T>) -> (out: Vec<T>)
    ensures out == *old(v), v.len() == 0,
{
    core::mem::take(v)
}

/// `s.to_vec()` (T3). The copies are the elements themselves: every `Clone` the
/// port hands in here (`Entry`) is written with that contract. Trusted one-liner.
#[verifier::external_body]
pub fn slice_to_vec<T: Clone>(s: &[T]) -> (out: Vec<T>)
    ensures out@ == s@,
{
    s.to_vec()
}

/// Byte-slice comparison (T3: `Vec<u8> == &[u8]` and `&[u8] == &[u8]` have no
/// vstd spec). Trusted one-liner.
#[verifier::external_body]
pub fn bytes_eq(a: &[u8], b: &[u8]) -> (r: bool)
    ensures r == (a@ == b@),
{
    a == b
}

/// [fix F9] `n.to_le_bytes().to_vec()` (T3: `to_le_bytes` has no vstd spec). Trusted one-liner.
#[verifier::external_body]
pub fn u64_le_bytes(n: u64) -> (out: Vec<u8>)
    ensures out@ == crate::ports::raftrs::read_only::id_bytes(n),
{
    n.to_le_bytes().to_vec()
}

/// `v[lo..hi].to_vec()` (T3: `to_vec` has no vstd spec). Trusted one-liner.
#[verifier::external_body]
pub fn vec_subrange_clone<T: Clone>(v: &Vec<T>, lo: usize, hi: usize) -> (out: Vec<T>)
    requires lo <= hi <= v.len(),
    ensures out@ == v@.subrange(lo as int, hi as int),
{
    v[lo..hi].to_vec()
}

/// T6: the sorts raft-rs does through `sort_unstable[_by]`. Trusted
/// bodies (std's sort); the contracts state what the callers rely on.
/// Route A of the probe (a verified insertion sort) is A3 work if the
/// quorum proof needs the multiset fact discharged rather than assumed.
#[verifier::external_body]
pub fn sort_u64_asc(v: &mut Vec<u64>)
    ensures
        v@.to_multiset() == old(v)@.to_multiset(),
        forall|i: int, j: int| #![trigger v@[i], v@[j]] 0 <= i < j < v@.len() ==> v@[i] <= v@[j],
{
    v.sort_unstable();
}

/// [port, A3] `p` is a permutation of `0..n`.
pub open spec fn is_perm(p: Seq<int>, n: int) -> bool {
    &&& p.len() == n
    &&& p.no_duplicates()
    &&& forall|i: int| 0 <= i < n ==> 0 <= #[trigger] p[i] < n
}

// [port, A3] The sort is a permutation: stated as a witness (what the
// commit-index quorum proof uses), besides the multiset form.
#[verifier::external_body]
pub fn sort_index_desc(v: &mut Vec<crate::ports::raftrs::quorum::Index>)
    ensures
        v@.len() == old(v)@.len(),
        v@.map_values(|x: crate::ports::raftrs::quorum::Index| x.index).to_multiset()
            == old(v)@.map_values(|x: crate::ports::raftrs::quorum::Index| x.index).to_multiset(),
        forall|i: int, j: int| #![trigger v@[i], v@[j]] 0 <= i < j < v@.len() ==> v@[i].index >= v@[j].index,
        exists|p: Seq<int>| #[trigger] is_perm(p, old(v)@.len() as int)
            && forall|i: int| 0 <= i < v@.len() ==> v@[i] == old(v)@[#[trigger] p[i]],
{
    v.sort_by(|a, b| b.index.cmp(&a.index));
}

pub mod cmp {
    use vstd::prelude::*;
    pub use core::cmp::Ordering;

    pub fn min(a: u64, b: u64) -> (r: u64)
        ensures r == if a < b { a } else { b },
    {
        if a < b { a } else { b }
    }

    pub fn max(a: u64, b: u64) -> (r: u64)
        ensures r == if a > b { a } else { b },
    {
        if a > b { a } else { b }
    }
}

} // verus!

pub mod slog {
    use vstd::prelude::*;

    verus! {
    /// Unit logger: keeps `logger: Logger` fields and `&Logger` parameters.
    /// (inside verus!: it is a field of verified structs)
    #[derive(Clone, Debug)]
    pub struct Logger;

    impl Logger {
        pub fn new(&self, _kv: ()) -> Logger { Logger }
        pub fn root(_drain: (), _kv: ()) -> Logger { Logger }
    }

    impl Default for Logger {
        fn default() -> Logger { Logger }
    }
    } // verus!

    // Each expands to `()` so call sites work in statement and expression
    // position alike (raft-rs uses `_ => info!(...)` match arms).
    macro_rules! o { ($($t:tt)*) => { () }; }
    macro_rules! trace { ($($t:tt)*) => { () }; }
    macro_rules! debug { ($($t:tt)*) => { () }; }
    macro_rules! info { ($($t:tt)*) => { () }; }
    macro_rules! error { ($($t:tt)*) => { () }; }
    macro_rules! crit { ($($t:tt)*) => { () }; }
    pub(crate) use {crit, debug, error, info, o, trace};
    // `warn` cannot be re-exported by `use` (it collides with the built-in
    // `#[warn]` attribute); it is defined textually in mod.rs instead, ahead
    // of the module declarations, and dropped from raft.rs's import list.
}

pub mod rand {
    use std::ops::Range;
    use std::sync::atomic::{AtomicU64, Ordering};
    use vstd::prelude::*;

    /// Generator state; 0 means "not seeded yet". The seed is drawn from the
    /// OS on first use (`std::collections::hash_map::RandomState` is seeded
    /// from OS entropy per process, and is the only std-only entropy source),
    /// so every process, and every restart, walks a different sequence --
    /// raft's randomized election timeout only breaks split votes if the
    /// replicas differ (a fixed seed made every fresh process draw the same
    /// timeouts; the differential harness pins the range, so it cannot see
    /// this). Never affects the refinement: the spec's LTimeout is
    /// unconditionally enabled, the drawn value only decides *when*.
    static STATE: AtomicU64 = AtomicU64::new(0);

    fn os_seed() -> u64 {
        use std::hash::{BuildHasher, Hasher};
        let mut h = std::collections::hash_map::RandomState::new().build_hasher();
        h.write_u64(std::process::id() as u64);
        let s = h.finish();
        if s == 0 { 0x9E37_79B9_7F4A_7C15 } else { s }
    }

    verus! {
    pub struct ThreadRng;

    pub fn rng() -> ThreadRng { ThreadRng }

    pub trait Rng {
        fn random_range(&mut self, r: Range<usize>) -> (out: usize)
            requires r.start < r.end,
            ensures r.start <= out < r.end;
    }

    impl Rng for ThreadRng {
        /// xorshift64*; uniform enough for timeout jitter, no dependency.
        /// (trusted body: atomics are outside the subset; the contract is
        /// all the election timer needs)
        #[verifier::external_body]
        fn random_range(&mut self, r: Range<usize>) -> (out: usize)
            ensures r.start <= out < r.end,
        {
            let mut x = STATE.load(Ordering::Relaxed);
            if x == 0 {
                x = os_seed();
            }
            x ^= x >> 12;
            x ^= x << 25;
            x ^= x >> 27;
            STATE.store(x, Ordering::Relaxed);
            let v = x.wrapping_mul(0x2545_F491_4F6C_DD1D);
            let span = (r.end - r.start) as u64;
            r.start + (v % span) as usize
        }
    }
    } // verus!
}

/// fxhash's algorithm (rustc's `FxHasher`), so the maps keyed by peer id hash
/// the way raft-rs's do. The hasher itself is plain Rust outside the verified
/// region; Verus only needs the `BuildHasher` type and the axiom below, the
/// counterpart of vstd's `axiom_random_state_builds_valid_hashers` (a
/// deterministic hasher builds valid hashers).
pub mod fx {
    use vstd::prelude::*;
    const SEED: u64 = 0x51_7c_c1_b7_27_22_0a_95;

    verus! {
    pub struct FxHasher { pub hash: u64 }

    #[derive(Clone, Copy)]
    pub struct FxBuildHasher;

    impl Default for FxBuildHasher {
        fn default() -> FxBuildHasher { FxBuildHasher }
    }

    /// Trusted, like vstd's axiom for `RandomState`: `FxHasher` is deterministic
    /// and hashes equal keys equally, which is all `builds_valid_hashers` asks.
    pub broadcast proof fn axiom_fx_builds_valid_hashers()
        ensures #[trigger] vstd::std_specs::hash::builds_valid_hashers::<FxBuildHasher>(),
    {
        admit();
    }

    /// `HashMap::with_capacity_and_hasher` (vstd only specifies the `RandomState`
    /// constructors; since 0.2026.10.08 it specifies `HashSet`'s, so that shim is gone)
    pub assume_specification<K, V, S>[ std::collections::HashMap::<K, V, S>::with_capacity_and_hasher ](
        capacity: usize, hasher: S,
    ) -> (m: std::collections::HashMap<K, V, S>)
        ensures m@ == Map::<K, V>::empty();
    } // verus!

    impl FxHasher {
        #[inline]
        fn add_to_hash(&mut self, i: u64) {
            self.hash = (self.hash.rotate_left(5) ^ i).wrapping_mul(SEED);
        }
    }

    impl core::hash::Hasher for FxHasher {
        #[inline]
        fn write(&mut self, bytes: &[u8]) {
            let mut b = bytes;
            while b.len() >= 8 {
                self.add_to_hash(u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]));
                b = &b[8..];
            }
            if b.len() >= 4 {
                self.add_to_hash(u32::from_le_bytes([b[0], b[1], b[2], b[3]]) as u64);
                b = &b[4..];
            }
            if b.len() >= 2 {
                self.add_to_hash(u16::from_le_bytes([b[0], b[1]]) as u64);
                b = &b[2..];
            }
            if let Some(&x) = b.first() {
                self.add_to_hash(x as u64);
            }
        }
        #[inline] fn write_u8(&mut self, i: u8) { self.add_to_hash(i as u64); }
        #[inline] fn write_u16(&mut self, i: u16) { self.add_to_hash(i as u64); }
        #[inline] fn write_u32(&mut self, i: u32) { self.add_to_hash(i as u64); }
        #[inline] fn write_u64(&mut self, i: u64) { self.add_to_hash(i); }
        #[inline] fn write_usize(&mut self, i: usize) { self.add_to_hash(i as u64); }
        #[inline] fn finish(&self) -> u64 { self.hash }
    }

    impl core::hash::BuildHasher for FxBuildHasher {
        type Hasher = FxHasher;
        #[inline]
        fn build_hasher(&self) -> FxHasher { FxHasher { hash: 0 } }
    }
}

pub mod fail {
    macro_rules! fail_point { ($($t:tt)*) => { () }; }
    pub(crate) use fail_point;
}

pub mod raft_proto {
    pub use crate::ports::raftrs::eraftpb;
    pub use crate::ports::raftrs::eraftpb::{
        conf_state_eq, new_conf_change_single, ConfChangeI,
    };
    pub mod protocompat {
        pub use crate::ports::raftrs::eraftpb::{PbError, PbMessage, PbMessageExt};
    }
    pub mod prelude {
        pub use crate::ports::raftrs::eraftpb::{
            ConfChange, ConfChangeSingle, ConfChangeTransition, ConfChangeType, ConfChangeV2,
            ConfState, Entry, EntryType, HardState, Message, MessageType, Snapshot,
            SnapshotMetadata,
        };
    }
}
