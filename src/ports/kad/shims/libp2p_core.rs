//! `libp2p_core`: `Multiaddr` (as its byte encoding), `multihash::Multihash`, connection endpoints,
//! the upgrade traits, `util::unreachable`.
pub use super::libp2p_identity::PeerId;

pub mod multihash {
    use vstd::prelude::*;
    verus! {
    /// A multihash with at most `S` digest bytes: code, size, digest (`multihash::Multihash<S>`).
    /// [K2] Opaque to the verifier.
    #[verifier::external_body]
    #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
    #[verifier::external_derive] // Verus 0.2026.12 checks derives on opaque types; these stay outside verification, as before
    pub struct Multihash<const S: usize> { code: u64, size: u8, digest: [u8; 64] }
    } // verus!
    #[derive(Debug)]
    #[verifier::external_derive] // Verus 0.2026.12 checks derives on opaque types; these stay outside verification, as before
    pub struct Error;
    impl<const S: usize> Multihash<S> {
        pub fn wrap(code: u64, input: &[u8]) -> Result<Multihash<S>, Error> {
            if input.len() > S || input.len() > 64 { return Err(Error); }
            let mut digest = [0u8; 64];
            digest[..input.len()].copy_from_slice(input);
            Ok(Multihash { code, size: input.len() as u8, digest })
        }
        pub fn code(&self) -> u64 { self.code }
        pub fn size(&self) -> u8 { self.size }
        pub fn digest(&self) -> &[u8] { &self.digest[..self.size as usize] }
        pub fn to_bytes(&self) -> Vec<u8> {
            let mut out = Vec::new();
            write_varint(&mut out, self.code);
            write_varint(&mut out, self.size as u64);
            out.extend_from_slice(self.digest());
            out
        }
        pub fn from_bytes(bytes: &[u8]) -> Result<Multihash<S>, Error> {
            let (code, rest) = read_varint(bytes).ok_or(Error)?;
            let (size, rest) = read_varint(rest).ok_or(Error)?;
            if rest.len() != size as usize { return Err(Error); }
            Multihash::wrap(code, rest)
        }
    }
    fn write_varint(out: &mut Vec<u8>, mut v: u64) {
        loop {
            let b = (v & 0x7f) as u8;
            v >>= 7;
            if v == 0 { out.push(b); break; } else { out.push(b | 0x80); }
        }
    }
    fn read_varint(bytes: &[u8]) -> Option<(u64, &[u8])> {
        let mut v: u64 = 0;
        for (i, b) in bytes.iter().enumerate().take(10) {
            v |= ((b & 0x7f) as u64) << (7 * i);
            if b & 0x80 == 0 { return Some((v, &bytes[i + 1..])); }
        }
        None
    }
}

pub mod multiaddr {
    /// The components of an address the kad crate inspects.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub enum Protocol { P2p(super::PeerId), Other(Vec<u8>) }
}

use vstd::prelude::*;
verus! {
/// A multiaddress, held as its byte encoding (parsing into components is the crate's, KG7).
/// [K2] Opaque to the verifier.
#[verifier::external_body]
#[derive(PartialOrd, Ord, Hash)]
#[verifier::external_derive] // Verus 0.2026.12 checks derives on opaque types; these stay outside verification, as before
pub struct Multiaddr { bytes: Vec<u8> }

/// The address's byte encoding; two addresses are equal exactly when their encodings are.
pub uninterp spec fn addr_bytes(a: Multiaddr) -> Seq<u8>;

impl vstd::std_specs::cmp::PartialEqSpecImpl for Multiaddr {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &Multiaddr) -> bool { addr_bytes(*self) == addr_bytes(*other) }
}
impl PartialEq for Multiaddr {
    #[verifier::external_body]
    fn eq(&self, other: &Multiaddr) -> (r: bool) { self.bytes == other.bytes }
}
impl Eq for Multiaddr {}
impl Clone for Multiaddr {
    #[verifier::external_body]
    fn clone(&self) -> (r: Multiaddr)
        ensures r == *self,
    { Multiaddr { bytes: self.bytes.clone() } }
}
impl Multiaddr {
    /// Appends `/p2p/<peer>` unless the address already ends with it. (The crate also refuses an
    /// address that ends with a different peer's `/p2p`; detecting that needs the component parser,
    /// which is not in the port: such an address gets a second `/p2p` here.)
    #[verifier::external_body] // [K3] the encoding is not specified; callers read only `Ok`/`Err`
    pub fn with_p2p(self, peer: PeerId) -> Result<Multiaddr, Multiaddr> {
        let mut this = self;
        let mut component = vec![0xa5, 0x03]; // the varint of protocol code 421 (`p2p`)
        let id = peer.to_bytes();
        let mut len = id.len() as u64;
        loop {
            let b = (len & 0x7f) as u8;
            len >>= 7;
            if len == 0 { component.push(b); break; } else { component.push(b | 0x80); }
        }
        component.extend_from_slice(&id);
        if this.bytes.ends_with(&component) { return Ok(this); }
        this.bytes.extend_from_slice(&component);
        Ok(this)
    }
}
} // verus!
impl Default for Multiaddr { fn default() -> Multiaddr { Multiaddr { bytes: Vec::new() } } }
impl Multiaddr {
    pub fn empty() -> Multiaddr { Multiaddr { bytes: Vec::new() } }
    pub fn to_vec(&self) -> Vec<u8> { self.bytes.clone() }
    pub fn is_empty(&self) -> bool { self.bytes.is_empty() }
    pub fn iter(&self) -> std::vec::IntoIter<multiaddr::Protocol> {
        unimplemented!("shim: multiaddr component parsing is not in the port")
    }
    pub fn with(mut self, p: multiaddr::Protocol) -> Multiaddr {
        unimplemented!("shim: multiaddr component encoding is not in the port")
    }
}
impl TryFrom<Vec<u8>> for Multiaddr {
    type Error = std::io::Error;
    fn try_from(bytes: Vec<u8>) -> Result<Multiaddr, std::io::Error> { Ok(Multiaddr { bytes }) }
}
impl std::fmt::Debug for Multiaddr {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { write!(f, "Multiaddr({:?})", self.bytes) }
}
impl std::fmt::Display for Multiaddr {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { std::fmt::Debug::fmt(self, f) }
}

verus! { // [K3-5] visible to the verifier: the handler's events carry the connection's endpoint
#[derive(Debug, Copy, Clone, PartialEq, Eq, Hash)]
pub enum Endpoint { Dialer, Listener }
} // verus!
pub mod transport {
    use vstd::prelude::*;
    verus! { // [K3-5]
    #[derive(Debug, Copy, Clone, PartialEq, Eq, Hash, Default)]
    pub enum PortUse { Reuse, #[default] New }
    } // verus!
}
verus! { // [K3-5]
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum ConnectedPoint {
    Dialer { address: Multiaddr, role_override: Endpoint, port_use: transport::PortUse },
    Listener { local_addr: Multiaddr, send_back_addr: Multiaddr },
}
} // verus!
verus! { // [K3-4b] read by the verified `on_address_change`
impl ConnectedPoint {
    pub fn get_remote_address(&self) -> &Multiaddr {
        match self { ConnectedPoint::Dialer { address, .. } => address, ConnectedPoint::Listener { send_back_addr, .. } => send_back_addr }
    }
}
} // verus! [K3-4b]
impl ConnectedPoint {
    pub fn is_dialer(&self) -> bool { matches!(self, ConnectedPoint::Dialer { .. }) }
    pub fn is_listener(&self) -> bool { matches!(self, ConnectedPoint::Listener { .. }) }
}

pub mod upgrade {
    pub trait UpgradeInfo {
        type Info: AsRef<str> + Clone;
        type InfoIter: IntoIterator<Item = Self::Info>;
        fn protocol_info(&self) -> Self::InfoIter;
    }
    pub trait InboundUpgrade<C>: UpgradeInfo {
        type Output;
        type Error;
        type Future: std::future::Future<Output = Result<Self::Output, Self::Error>>;
        fn upgrade_inbound(self, socket: C, info: Self::Info) -> Self::Future;
    }
    pub trait OutboundUpgrade<C>: UpgradeInfo {
        type Output;
        type Error;
        type Future: std::future::Future<Output = Result<Self::Output, Self::Error>>;
        fn upgrade_outbound(self, socket: C, info: Self::Info) -> Self::Future;
    }
    /// An upgrade that refuses every protocol.
    #[derive(Debug, Copy, Clone)]
    pub struct DeniedUpgrade;
    impl UpgradeInfo for DeniedUpgrade {
        type Info = &'static str;
        type InfoIter = std::iter::Empty<&'static str>;
        fn protocol_info(&self) -> Self::InfoIter { std::iter::empty() }
    }
    impl<C> InboundUpgrade<C> for DeniedUpgrade {
        type Output = std::convert::Infallible;
        type Error = std::convert::Infallible;
        type Future = std::future::Pending<Result<Self::Output, Self::Error>>;
        fn upgrade_inbound(self, _: C, _: Self::Info) -> Self::Future { std::future::pending() }
    }
    use super::super::either::Either;
    use super::super::futures::future::Either as FutEither;
    /// An `Either` of upgrades negotiates either side; its output is a `future::Either`.
    #[derive(Debug, Clone)]
    pub enum EitherName<A, B> { A(A), B(B) }
    impl<A: AsRef<str>, B: AsRef<str>> AsRef<str> for EitherName<A, B> {
        fn as_ref(&self) -> &str { match self { EitherName::A(a) => a.as_ref(), EitherName::B(b) => b.as_ref() } }
    }
    impl<A: UpgradeInfo, B: UpgradeInfo> UpgradeInfo for Either<A, B> {
        type Info = EitherName<A::Info, B::Info>;
        type InfoIter = Vec<Self::Info>;
        fn protocol_info(&self) -> Self::InfoIter {
            match self {
                Either::Left(a) => a.protocol_info().into_iter().map(EitherName::A).collect(),
                Either::Right(b) => b.protocol_info().into_iter().map(EitherName::B).collect(),
            }
        }
    }
    impl<C, A: InboundUpgrade<C>, B: InboundUpgrade<C>> InboundUpgrade<C> for Either<A, B> {
        type Output = FutEither<A::Output, B::Output>;
        type Error = FutEither<A::Error, B::Error>;
        type Future = std::future::Pending<Result<Self::Output, Self::Error>>;
        fn upgrade_inbound(self, _: C, _: Self::Info) -> Self::Future { unimplemented!("shim: upgrades are not negotiated in the port") }
    }
}

pub mod util {
    /// `libp2p_core::util::unreachable`: an uninhabited value has no cases.
    pub fn unreachable(x: std::convert::Infallible) -> ! { match x {} }
}
