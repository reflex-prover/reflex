//! `libp2p_identity::PeerId`: a peer identity as the multihash of its public key (byte representation
//! as in the crate: the multihash's code, length and digest).
use super::libp2p_core::multihash::Multihash;
use vstd::prelude::*;
use vstd::std_specs::cmp::PartialEqSpecImpl;

verus! {

/// [K2] Opaque to the verifier; two peer ids are equal exactly when their byte encodings are.
#[verifier::external_body]
#[derive(Clone, Copy, PartialOrd, Ord, Hash)]
#[verifier::external_derive] // Verus 0.2026.12 checks derives on opaque types; these stay outside verification, as before
pub struct PeerId { multihash: Multihash<64> }

/// The peer id's byte encoding (what `to_bytes` returns).
pub uninterp spec fn peer_bytes(p: PeerId) -> Seq<u8>;

/// [K2] Trusted: a peer id is its multihash, and `to_bytes` encodes the multihash injectively (code,
/// length, digest), so equal encodings are equal ids.
pub broadcast proof fn axiom_peer_bytes_injective(a: PeerId, b: PeerId)
    ensures #[trigger] peer_bytes(a) == #[trigger] peer_bytes(b) ==> a == b,
{ admit(); }

/// [K2] Trusted: `PeerId`'s `Eq` and `Hash` are those of the multihash it wraps (derived), so it obeys
/// vstd's key model for hash maps and sets.
pub broadcast proof fn axiom_peer_id_key_model()
    ensures #[trigger] vstd::std_specs::hash::obeys_key_model::<PeerId>(),
{ admit(); }

impl PartialEqSpecImpl for PeerId {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &PeerId) -> bool { peer_bytes(*self) == peer_bytes(*other) }
}
impl PartialEq for PeerId {
    #[verifier::external_body]
    fn eq(&self, other: &PeerId) -> (r: bool) { self.multihash == other.multihash }
}
impl Eq for PeerId {}

impl PeerId {
    #[verifier::external_body]
    pub fn from_bytes(data: &[u8]) -> (r: Result<PeerId, ParseError>)
        ensures r matches Ok(p) ==> peer_bytes(p) == data@,
    {
        PeerId::from_multihash(Multihash::from_bytes(data).map_err(|_| ParseError)?).map_err(|_| ParseError)
    }
    #[verifier::external_body]
    pub fn to_bytes(self) -> (r: Vec<u8>)
        ensures r@ == peer_bytes(self),
    { self.multihash.to_bytes() }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParseError;

} // verus!

impl std::fmt::Display for ParseError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { write!(f, "invalid peer id") }
}
impl std::error::Error for ParseError {}

const MULTIHASH_IDENTITY_CODE: u64 = 0;
const MULTIHASH_SHA256_CODE: u64 = 0x12;

impl PeerId {
    pub fn from_multihash(multihash: Multihash<64>) -> Result<PeerId, Multihash<64>> {
        match multihash.code() {
            MULTIHASH_SHA256_CODE => Ok(PeerId { multihash }),
            MULTIHASH_IDENTITY_CODE if multihash.digest().len() <= 42 => Ok(PeerId { multihash }),
            _ => Err(multihash),
        }
    }
    /// A peer id from 32 random bytes under the identity hash, as the crate's `PeerId::random` does.
    pub fn random() -> PeerId {
        let peer_id = super::rand::random::<[u8; 32]>();
        PeerId { multihash: Multihash::wrap(MULTIHASH_IDENTITY_CODE, &peer_id).expect("The digest size is never too large") }
    }
    pub fn to_base58(self) -> String { self.to_bytes().iter().map(|b| format!("{b:02x}")).collect() }
}
impl From<PeerId> for Multihash<64> { fn from(p: PeerId) -> Multihash<64> { p.multihash } }
impl AsRef<Multihash<64>> for PeerId { fn as_ref(&self) -> &Multihash<64> { &self.multihash } }
impl std::fmt::Debug for PeerId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { f.debug_tuple("PeerId").field(&self.to_base58()).finish() }
}
impl std::fmt::Display for PeerId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { self.to_base58().fmt(f) }
}
