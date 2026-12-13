//! Port of rust-libp2p `protocols/kad/src/kbucket/key.rs` (pinned: third_party/libp2p-kad.lock).
//! Seeded verbatim by scripts/port_seed_kad.py (import re-anchoring and dropping proc-macro
//! attributes only); every further edit is logged in docs/ghost-log/libp2p/port-audit.md.

// Copyright 2018 Parity Technologies (UK) Ltd.
//
// Permission is hereby granted, free of charge, to any person obtaining a
// copy of this software and associated documentation files (the "Software"),
// to deal in the Software without restriction, including without limitation
// the rights to use, copy, modify, merge, publish, distribute, sublicense,
// and/or sell copies of the Software, and to permit persons to whom the
// Software is furnished to do so, subject to the following conditions:
//
// The above copyright notice and this permission notice shall be included in
// all copies or substantial portions of the Software.
//
// THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS
// OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
// FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
// AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
// LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING
// FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
// DEALINGS IN THE SOFTWARE.
#![allow(clippy::manual_div_ceil)]

use std::{
    borrow::Borrow,
    hash::{Hash, Hasher},
};

use crate::ports::kad::shims::libp2p_core::multihash::Multihash;
use crate::ports::kad::shims::libp2p_identity::PeerId;
use crate::ports::kad::shims::sha2::{
    Digest, Sha256,
    digest::common::array::{Array, typenum::U32},
};

use crate::ports::kad::record;
use vstd::prelude::*; // [port, K2]
use crate::ports::kad::shims::libp2p_identity::peer_bytes; // [port, K3]

crate::ports::kad::shims::uint::construct_uint! {
    /// 256-bit unsigned integer.
    pub struct U256(4);
}

/// A `Key` in the DHT keyspace with preserved preimage.
///
/// Keys in the DHT keyspace identify both the participating nodes, as well as
/// the records stored in the DHT.
///
/// `Key`s have an XOR metric as defined in the Kademlia paper, i.e. the bitwise XOR of
/// the hash digests, interpreted as an integer. See [`Key::distance`].
verus! { // [port, K2] the key types are visible to the verifier

broadcast use crate::ports::hash_wf::group_tables_wf; // [trusted, Verus 0.2026.12] see ports/hash_wf.rs
// [port, K3, T9-derive] `#[derive(Clone)]` -> the same clone, written out below with its contract
#[derive(Copy, Debug)]
pub struct Key<T> {
    preimage: T,
    bytes: KeyBytes,
}

impl<T: Clone> Clone for Key<T> { // [port, K3, T9-derive] the derived clone: field by field
    fn clone(&self) -> (r: Self)
        ensures r.spec_bytes() == self.spec_bytes(),
    {
        Key { preimage: self.preimage.clone(), bytes: self.bytes.clone() }
    }
}

impl<T> Key<T> {
    /// Constructs a new `Key` by running the given value through a random
    /// oracle.
    ///
    /// The preimage of type `T` is preserved. See [`Key::preimage`] and
    /// [`Key::into_preimage`].
    #[verifier::external_body] // [port, K2] hashes the preimage (SHA-256, a shim); signature-level
    pub fn new(preimage: T) -> (r: Key<T>)
    where
        T: Borrow<[u8]>,
        ensures // [port, K3] contract
            r.spec_preimage() == preimage,
            r.spec_bytes() == kb_of(borrow_bytes(preimage)),
    {
        let bytes = KeyBytes::new(preimage.borrow());
        Key { preimage, bytes }
    }

    /// [port, K3] The preimage, for contracts.
    pub closed spec fn spec_preimage(&self) -> T { self.preimage }

    /// [port, K3] The hashed bytes, for contracts.
    pub closed spec fn spec_bytes(&self) -> KeyBytes { self.bytes }

    /// Borrows the preimage of the key.
    pub fn preimage(&self) -> (r: &T)
        ensures *r == self.spec_preimage(), // [port, K3] contract
    {
        &self.preimage
    }

    /// Converts the key into its preimage.
    pub fn into_preimage(self) -> (r: T)
        ensures r == self.spec_preimage(), // [port, K7-1] contract
    {
        self.preimage
    }

    /// Computes the distance of the keys according to the XOR metric.
    #[verifier::external_body] // [port, K2] the XOR metric is computed outside the verifier (signature-level)
    pub fn distance<U>(&self, other: &U) -> (r: Distance)
    where
        U: AsRef<KeyBytes>,
        ensures dist_val(r) == kb_dist(self.spec_bytes(), asref_kb(other)), // [port, K3] contract
    {
        self.bytes.distance(other)
    }

    /// Exposing the hashed bytes.
    #[verifier::external] // [port, K2] not yet verified
    pub fn hashed_bytes(&self) -> &[u8] {
        &self.bytes.0
    }

    /// Returns the uniquely determined key with the given distance to `self`.
    ///
    /// This implements the following equivalence:
    ///
    /// `self xor other = distance <==> other = self xor distance`
    #[verifier::external] // [port, K2] not yet verified
    pub fn for_distance(&self, d: Distance) -> KeyBytes {
        self.bytes.for_distance(d)
    }
}
} // verus! [port, K2]

impl<T> From<Key<T>> for KeyBytes {
    fn from(key: Key<T>) -> KeyBytes {
        key.bytes
    }
}

impl<const S: usize> From<Multihash<S>> for Key<Multihash<S>> {
    fn from(m: Multihash<S>) -> Self {
        let bytes = KeyBytes(Sha256::digest(m.to_bytes()));
        Key { preimage: m, bytes }
    }
}

verus! { // [port, K2]
// [port, K2] vstd's `From` extension: this impl is specified by its own `ensures`
impl vstd::std_specs::convert::FromSpecImpl<PeerId> for Key<PeerId> {
    open spec fn obeys_from_spec() -> bool { false }
    uninterp spec fn from_spec(p: PeerId) -> Key<PeerId>;
}
impl From<PeerId> for Key<PeerId> {
    #[verifier::external_body] // [port, K2] hashes the peer id (SHA-256, a shim)
    fn from(p: PeerId) -> (r: Self)
        ensures r.spec_preimage() == p, r.spec_bytes() == kb_of(peer_bytes(p)), // [port, K3] contract
    {
        let bytes = KeyBytes(Sha256::digest(p.to_bytes()));
        Key { preimage: p, bytes }
    }
}
} // verus! [port, K2]

impl From<Vec<u8>> for Key<Vec<u8>> {
    fn from(b: Vec<u8>) -> Self {
        Key::new(b)
    }
}

impl From<record::Key> for Key<record::Key> {
    fn from(k: record::Key) -> Self {
        Key::new(k)
    }
}

impl<T> AsRef<KeyBytes> for Key<T> {
    fn as_ref(&self) -> &KeyBytes {
        &self.bytes
    }
}

impl<T, U> PartialEq<Key<U>> for Key<T> {
    fn eq(&self, other: &Key<U>) -> bool {
        self.bytes == other.bytes
    }
}

impl<T> Eq for Key<T> {}

impl<T> Hash for Key<T> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.bytes.0.hash(state);
    }
}

/// The raw bytes of a key in the DHT keyspace.
verus! { // [port, K2]
#[verifier::external_body] // [port, K2] opaque to the verifier
#[derive(PartialEq, Eq, Clone, Copy, Debug)]
#[verifier::external_derive] // Verus 0.2026.12 checks derives on opaque types; these stay outside verification, as before
pub struct KeyBytes(Array<u8, U32>);

/// [trusted, Verus 0.2026.12] The derived `Clone` of `KeyBytes` (a `Copy` array of bytes) returns its argument.
/// Verus up to 0.2026.10 gave a derived clone this contract by itself; with the derive outside verification
/// (`external_derive`) it is stated here.
pub assume_specification[ <KeyBytes as Clone>::clone ](k: &KeyBytes) -> (r: KeyBytes)
    ensures r == *k;
} // verus! [port, K2]

verus! { // [port, K2]
impl KeyBytes {
    /// Computes the distance of the keys according to the XOR metric.
    #[verifier::external_body] // [port, K2] the XOR metric is computed outside the verifier (signature-level)
    pub fn distance<U>(&self, other: &U) -> (r: Distance)
    where
        U: AsRef<KeyBytes>,
        ensures dist_val(r) == kb_dist(*self, asref_kb(other)), // [port, K3] contract
    {
        let a = U256::from_big_endian(self.0.as_slice());
        let b = U256::from_big_endian(other.as_ref().0.as_slice());
        Distance(a ^ b)
    }
}

/// A distance between two keys in the DHT keyspace.
// [port, K2, T9-derive] opaque to the verifier; `PartialEq`, `Eq`, `PartialOrd`, `Ord` are the derived
// comparisons of the `U256`, written out with their specification (below); `Default` moves outside
#[verifier::external_body]
#[derive(Copy, Clone, Debug)]
#[verifier::external_derive] // Verus 0.2026.12 checks derives on opaque types; these stay outside verification, as before
pub struct Distance(pub U256);

/// [port, K3] The hashed bytes of a byte string (SHA-256 into the key space; trusted injective, KG1).
pub uninterp spec fn kb_of(b: Seq<u8>) -> KeyBytes;

/// [port, K3] The bytes a preimage hashes (its `Borrow<[u8]>`); pinned for the preimages the port uses.
pub uninterp spec fn borrow_bytes<T>(t: T) -> Seq<u8>;

/// [port, K3] The key bytes a value lends (its `AsRef<KeyBytes>`); pinned for keys and key bytes.
pub uninterp spec fn asref_kb<U>(u: &U) -> KeyBytes;

/// [port, K3] The peer a key's bytes belong to, as the spec's rank (trusted injective, KG1; pinned to
/// `peer_rank` for peer keys in `view.rs`).
pub uninterp spec fn rank_of_kb(kb: KeyBytes) -> nat;

pub broadcast proof fn axiom_rank_of_kb_injective(a: KeyBytes, b: KeyBytes)
    ensures #![trigger rank_of_kb(a), rank_of_kb(b)] rank_of_kb(a) == rank_of_kb(b) ==> a == b,
{ admit(); }

/// [port, K3] The XOR distance of two keys, as an integer.
pub uninterp spec fn kb_dist(a: KeyBytes, b: KeyBytes) -> nat;

/// [port, K3] Trusted: the borrowed and lent bytes are the ones the types hold.
pub broadcast proof fn axiom_borrow_record_key(k: record::Key)
    ensures #[trigger] borrow_bytes(k) == k@,
{ admit(); }
pub broadcast proof fn axiom_borrow_vec(v: Vec<u8>)
    ensures #[trigger] borrow_bytes(v) == v@,
{ admit(); }
pub broadcast proof fn axiom_asref_key<T>(k: &Key<T>)
    ensures #[trigger] asref_kb(k) == k.spec_bytes(),
{ admit(); }
/// [port, K3, T9-call] A generic `x.as_ref()` with `x: U: AsRef<KeyBytes>`, through a forwarder that states which
/// bytes it lends (vstd has no specification of `AsRef`).
#[verifier::external_body]
pub fn kb_ref<U: AsRef<KeyBytes>>(u: &U) -> (r: &KeyBytes)
    ensures *r == asref_kb(u),
{
    u.as_ref()
}

pub broadcast proof fn axiom_asref_key_bytes(k: &KeyBytes)
    ensures #[trigger] asref_kb(k) == *k,
{ admit(); }

/// [port, K3] Trusted (KG1, XOR): the distance is symmetric, and from one target distinct keys are at
/// distinct distances; hashing is injective.
pub broadcast proof fn axiom_kb_dist_symmetric(a: KeyBytes, b: KeyBytes)
    ensures #[trigger] kb_dist(a, b) == kb_dist(b, a),
{ admit(); }
/// [port, K3] Trusted (XOR): a key is at distance zero only from itself.
pub broadcast proof fn axiom_kb_dist_zero(a: KeyBytes, b: KeyBytes)
    ensures #[trigger] kb_dist(a, b) == 0 <==> a == b,
{ admit(); }
pub broadcast proof fn axiom_kb_dist_injective(a: KeyBytes, b: KeyBytes, c: KeyBytes)
    ensures #![trigger kb_dist(a, b), kb_dist(a, c)] kb_dist(a, b) == kb_dist(a, c) ==> b == c,
{ admit(); }
pub broadcast proof fn axiom_kb_of_injective(a: Seq<u8>, b: Seq<u8>)
    ensures #![trigger kb_of(a), kb_of(b)] kb_of(a) == kb_of(b) ==> a == b,
{ admit(); }

/// [port, K2] The distance as an integer (the `U256`'s value).
pub uninterp spec fn dist_val(d: Distance) -> nat;

/// [port, K3] Bit `i` of a distance (the `U256`'s `bit(i)`).
pub uninterp spec fn dist_bit(d: Distance, i: nat) -> bool;

/// [port, K3, T9-call] `d.0.bit(i)`: the field of the opaque `Distance` is read through this forwarder.
#[verifier::external_body]
pub fn distance_bit(d: &Distance, i: usize) -> (r: bool)
    ensures r == dist_bit(*d, i as nat),
{
    d.0.bit(i)
}

/// [port, K3] Trusted (the `U256` arithmetic): the integer part of the logarithm of a non-zero distance is a set bit.
pub proof fn axiom_top_bit(d: Distance)
    requires dist_val(d) != 0,
    ensures dist_bit(d, log2(dist_val(d))),
{ admit(); }

/// [port, K3] Trusted (the `U256` arithmetic): the bits above the integer logarithm are clear, and all bits of a zero
/// distance are.
pub proof fn axiom_high_bits_clear(d: Distance, j: nat)
    requires j < 256, dist_val(d) == 0 || j > log2(dist_val(d)),
    ensures !dist_bit(d, j),
{ admit(); }

/// [port, K3] A key whose bytes are its peer's hash (every key the behaviour builds from a peer is `Key::from(peer)`).
pub uninterp spec fn honest_key<TKey>(k: TKey) -> bool;

/// [port, K3] For peer keys, honesty is the hash of the preimage.
pub broadcast proof fn axiom_honest_key(k: Key<PeerId>)
    ensures #[trigger] honest_key(k) <==> k.spec_bytes() == kb_of(peer_bytes(k.spec_preimage())),
{ admit(); }

/// [port, K3, KG23] The bytes an application's key stands for: the bytes it is hashed from and converted to.
pub uninterp spec fn app_key_bytes<K>(k: K) -> Seq<u8>;

/// [port, K3, T9-call, KG23] `key.clone().into()` into a `Key<K>`: trusted to hash the key's bytes (the application's
/// key type converts to its hashed key and to its bytes consistently, as `PeerId` and `record::Key` do).
#[verifier::external_body]
pub fn into_kbucket_key_k3<K: Clone + Into<Key<K>>>(k: &K) -> (r: Key<K>)
    ensures r.spec_bytes() == kb_of(app_key_bytes(*k)),
{
    k.clone().into()
}

/// [port, K3, T9-call, KG23] `key.into()` into a `Vec<u8>`: the key's bytes.
#[verifier::external_body]
pub fn into_vec_k3<K: Into<Vec<u8>>>(k: K) -> (r: Vec<u8>)
    ensures r@ == app_key_bytes(k),
{
    k.into()
}

/// [port, K3] The hashed bytes a target converts into (`Into<KeyBytes>`).
pub uninterp spec fn into_kb<T>(t: T) -> KeyBytes;

/// [port, K3] A key converts into its hashed bytes (`From<Key<T>> for KeyBytes`).
pub broadcast proof fn axiom_into_kb_key<T>(k: Key<T>)
    ensures #[trigger] into_kb(k) == k.spec_bytes(),
{ admit(); }

/// [port, K3] Trusted (a `U256` is below 2^256): the integer logarithm of a distance is below 256.
pub proof fn axiom_log2_bound(d: Distance)
    ensures log2(dist_val(d)) < 256,
{ admit(); }

/// [port, K2] Trusted: a distance is its integer value.
pub broadcast proof fn axiom_dist_val_injective(a: Distance, b: Distance)
    ensures #[trigger] dist_val(a) == #[trigger] dist_val(b) ==> a == b,
{ admit(); }

/// [port, K2] The order of the integer values.
pub open spec fn dist_cmp(a: Distance, b: Distance) -> std::cmp::Ordering {
    if dist_val(a) < dist_val(b) { std::cmp::Ordering::Less }
    else if dist_val(a) == dist_val(b) { std::cmp::Ordering::Equal }
    else { std::cmp::Ordering::Greater }
}

impl vstd::std_specs::cmp::PartialEqSpecImpl for Distance {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &Distance) -> bool { dist_val(*self) == dist_val(*other) }
}
impl vstd::std_specs::cmp::PartialOrdSpecImpl for Distance {
    open spec fn obeys_partial_cmp_spec() -> bool { true }
    open spec fn partial_cmp_spec(&self, other: &Distance) -> Option<std::cmp::Ordering> {
        Some(dist_cmp(*self, *other))
    }
}
impl vstd::std_specs::cmp::OrdSpecImpl for Distance {
    open spec fn obeys_cmp_spec() -> bool { true }
    open spec fn cmp_spec(&self, other: &Distance) -> std::cmp::Ordering { dist_cmp(*self, *other) }
}
impl PartialEq for Distance {
    #[verifier::external_body]
    fn eq(&self, other: &Distance) -> (r: bool) { self.0 == other.0 }
}
impl Eq for Distance {}
impl PartialOrd for Distance {
    #[verifier::external_body]
    fn partial_cmp(&self, other: &Distance) -> (r: Option<std::cmp::Ordering>) { self.0.partial_cmp(&other.0) }
}
impl Ord for Distance {
    #[verifier::external_body]
    fn cmp(&self, other: &Distance) -> (r: std::cmp::Ordering) { self.0.cmp(&other.0) }
}

/// [port, K2] Trusted: the comparisons above are a total order (the integer order), as vstd's laws ask
/// of a `BTreeMap` key.
pub broadcast proof fn axiom_distance_obeys_cmp()
    ensures #[trigger] vstd::laws_cmp::obeys_cmp::<Distance>(),
{ admit(); }
} // verus! [port, K2]

impl Default for Distance { // [port, K2, T9-derive]
    fn default() -> Distance { Distance(U256::default()) }
}

impl KeyBytes {
    /// Creates a new key in the DHT keyspace by running the given
    /// value through a random oracle.
    pub fn new<T>(value: T) -> Self
    where
        T: Borrow<[u8]>,
    {
        KeyBytes(Sha256::digest(value.borrow()))
    }

    /// Returns the uniquely determined key with the given distance to `self`.
    ///
    /// This implements the following equivalence:
    ///
    /// `self xor other = distance <==> other = self xor distance`
    pub fn for_distance(&self, d: Distance) -> KeyBytes {
        let key_int = U256::from_big_endian(self.0.as_slice()) ^ d.0;
        KeyBytes(Array::from(key_int.to_big_endian()))
    }
}

impl AsRef<KeyBytes> for KeyBytes {
    fn as_ref(&self) -> &KeyBytes {
        self
    }
}

verus! { // [port, K3]
/// [port, K3] The integer part of the base-2 logarithm.
pub open spec fn log2(n: nat) -> nat
    decreases n,
{
    if n <= 1 { 0 } else { 1 + log2(n / 2) }
}

impl Distance {
    /// Returns the integer part of the base 2 logarithm of the [`Distance`].
    ///
    /// Returns `None` if the distance is zero.
    #[verifier::external_body] // [port, K3] the `U256` is opaque; trusted for the arithmetic it states
    pub fn ilog2(&self) -> (r: Option<u32>)
        ensures
            dist_val(*self) == 0 ==> r is None,
            dist_val(*self) != 0 ==> r == Some(log2(dist_val(*self)) as u32) && log2(dist_val(*self)) < 256,
    {
        (256 - self.0.leading_zeros()).checked_sub(1)
    }
}
} // verus! [port, K3]

#[cfg(test)]
mod tests {
    use quickcheck::*;

    use super::*;
    use crate::ports::kad::SHA_256_MH;

    impl Arbitrary for Key<PeerId> {
        fn arbitrary(_: &mut Gen) -> Key<PeerId> {
            Key::from(PeerId::random())
        }
    }

    impl Arbitrary for Key<Multihash<64>> {
        fn arbitrary(g: &mut Gen) -> Key<Multihash<64>> {
            let hash: [u8; 32] = core::array::from_fn(|_| u8::arbitrary(g));
            Key::from(Multihash::wrap(SHA_256_MH, &hash).unwrap())
        }
    }

    #[test]
    fn identity() {
        fn prop(a: Key<PeerId>) -> bool {
            a.distance(&a) == Distance::default()
        }
        quickcheck(prop as fn(_) -> _)
    }

    #[test]
    fn symmetry() {
        fn prop(a: Key<PeerId>, b: Key<PeerId>) -> bool {
            a.distance(&b) == b.distance(&a)
        }
        quickcheck(prop as fn(_, _) -> _)
    }

    #[test]
    fn triangle_inequality() {
        fn prop(a: Key<PeerId>, b: Key<PeerId>, c: Key<PeerId>) -> TestResult {
            let ab = a.distance(&b);
            let bc = b.distance(&c);
            let (ab_plus_bc, overflow) = ab.0.overflowing_add(bc.0);
            if overflow {
                TestResult::discard()
            } else {
                TestResult::from_bool(a.distance(&c) <= Distance(ab_plus_bc))
            }
        }
        quickcheck(prop as fn(_, _, _) -> _)
    }

    #[test]
    fn unidirectionality() {
        fn prop(a: Key<PeerId>, b: Key<PeerId>) -> bool {
            let d = a.distance(&b);
            (0..100).all(|_| {
                let c = Key::from(PeerId::random());
                a.distance(&c) != d || b == c
            })
        }
        quickcheck(prop as fn(_, _) -> _)
    }
}
