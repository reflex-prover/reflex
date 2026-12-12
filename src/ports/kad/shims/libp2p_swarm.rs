//! `libp2p_swarm`: the `NetworkBehaviour` and `ConnectionHandler` traits with the crate's method
//! signatures, the events the swarm hands them, dialing options, and the address sets the kad
//! behaviour keeps. The swarm itself (the event loop, connections, transports) is the host (KG6).
use super::libp2p_core::upgrade::{InboundUpgrade, OutboundUpgrade};
use super::libp2p_core::{transport::PortUse, ConnectedPoint, Endpoint, Multiaddr, PeerId};
use std::collections::HashSet;
use std::task::{Context, Poll};
use std::time::Duration;
use vstd::prelude::*;

// ---------------------------------------------------------------- identities and protocols

verus! {
/// [K2] Opaque to the verifier.
#[verifier::external_body]
#[derive(Debug, Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[verifier::external_derive] // Verus 0.2026.12 checks derives on opaque types; these stay outside verification, as before
pub struct ConnectionId(usize);

/// [K2] Opaque to the verifier (`Clone` is written out below the block).
#[verifier::external_body]
#[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[verifier::external_derive] // Verus 0.2026.12 checks derives on opaque types; these stay outside verification, as before
pub struct StreamProtocol { inner: std::borrow::Cow<'static, str> }
} // verus!
impl Clone for StreamProtocol { fn clone(&self) -> StreamProtocol { StreamProtocol { inner: self.inner.clone() } } }
impl ConnectionId {
    pub fn new_unchecked(id: usize) -> ConnectionId { ConnectionId(id) }
}

/// A protocol name (`StreamProtocol`); the crate accepts only names starting with `/`.
impl StreamProtocol {
    pub const fn new(s: &'static str) -> StreamProtocol {
        match s.as_bytes() {
            [b'/', ..] => {}
            _ => panic!("Protocols should start with a /"),
        }
        StreamProtocol { inner: std::borrow::Cow::Borrowed(s) }
    }
    pub fn try_from_owned(s: String) -> Result<StreamProtocol, InvalidProtocol> {
        if !s.starts_with('/') { return Err(InvalidProtocol); }
        Ok(StreamProtocol { inner: std::borrow::Cow::Owned(s) })
    }
}
#[derive(Debug)]
pub struct InvalidProtocol;
impl AsRef<str> for StreamProtocol { fn as_ref(&self) -> &str { &self.inner } }
impl std::fmt::Display for StreamProtocol {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { self.inner.fmt(f) }
}

/// A negotiated substream; opaque.
#[derive(Debug)]
pub struct Stream { _private: () }
impl super::futures::AsyncRead for Stream {}
impl super::futures::AsyncWrite for Stream {}
impl Unpin for Stream {}

verus! {
/// [K3-4b] Opaque to the verifier.
#[verifier::external_body]
#[derive(Debug)]
#[verifier::external_derive] // Verus 0.2026.12 checks derives on opaque types; these stay outside verification, as before
pub struct ConnectionDenied { inner: Box<dyn std::error::Error + Send + Sync + 'static> }
/// [K3-4b] Opaque to the verifier.
#[verifier::external_body]
#[derive(Debug)]
#[verifier::external_derive] // Verus 0.2026.12 checks derives on opaque types; these stay outside verification, as before
pub struct ConnectionError { _private: () }
#[derive(Debug)]
#[verifier::external_derive] // Verus 0.2026.12 checks derives on opaque types; these stay outside verification, as before
pub struct TransportError<E>(pub E);

#[derive(Debug)]
pub enum DialError {
    LocalPeerId { address: Multiaddr },
    NoAddresses,
    DialPeerConditionFalse(dial_opts::PeerCondition),
    Aborted,
    WrongPeerId { obtained: PeerId, address: Multiaddr },
    Denied { cause: ConnectionDenied },
    Transport(Vec<(Multiaddr, TransportError<std::io::Error>)>),
}
} // verus! [K3-4b] the dial errors the behaviour matches on
impl ConnectionDenied {
    pub fn new(cause: impl Into<Box<dyn std::error::Error + Send + Sync + 'static>>) -> Self { ConnectionDenied { inner: cause.into() } }
}

pub mod dial_opts {
    use super::{Multiaddr, PeerId};
    use vstd::prelude::*;
    verus! {
    #[derive(Debug, Copy, Clone, Default, PartialEq, Eq)]
    pub enum PeerCondition { Disconnected, NotDialing, #[default] DisconnectedAndNotDialing, Always }
    /// [K2] Opaque to the verifier.
    #[verifier::external_body]
    #[derive(Debug)]
    #[verifier::external_derive] // Verus 0.2026.12 checks derives on opaque types; these stay outside verification, as before
    pub struct DialOpts { peer_id: Option<PeerId>, condition: PeerCondition, addresses: Vec<Multiaddr>, extend_addresses_through_behaviour: bool }
    /// [K3] Opaque to the verifier.
    #[verifier::external_body]
    pub struct WithPeerId { peer_id: PeerId, condition: PeerCondition, addresses: Vec<Multiaddr>, extend: bool }
    impl DialOpts {
        #[verifier::external_body] // [K3]
        pub fn peer_id(peer_id: PeerId) -> WithPeerId {
            WithPeerId { peer_id, condition: PeerCondition::default(), addresses: Vec::new(), extend: true }
        }
    }
    impl WithPeerId {
        #[verifier::external_body] // [K3]
        pub fn build(self) -> DialOpts {
            DialOpts { peer_id: Some(self.peer_id), condition: self.condition, addresses: self.addresses, extend_addresses_through_behaviour: self.extend }
        }
    }
    } // verus!
    impl DialOpts {
        pub fn get_peer_id(&self) -> Option<PeerId> { self.peer_id }
    }
    impl WithPeerId {
        pub fn condition(mut self, condition: PeerCondition) -> Self { self.condition = condition; self }
        pub fn addresses(mut self, addresses: Vec<Multiaddr>) -> Self { self.addresses = addresses; self.extend = false; self }
    }
}
verus! {
/// [K2] Opaque to the verifier.
#[verifier::external_body]
#[derive(Debug)]
#[verifier::external_derive] // Verus 0.2026.12 checks derives on opaque types; these stay outside verification, as before
pub struct ListenOpts { _private: () }
/// [K2] Opaque to the verifier.
#[verifier::external_body]
#[derive(Debug, Copy, Clone, PartialEq, Eq, Hash)]
#[verifier::external_derive] // Verus 0.2026.12 checks derives on opaque types; these stay outside verification, as before
pub struct ListenerId(u64);

// ---------------------------------------------------------------- the behaviour side

#[derive(Debug, Clone)]
pub enum NotifyHandler { One(ConnectionId), Any }
#[derive(Debug, Clone)]
pub enum CloseConnection { One(ConnectionId), All }

#[derive(Debug)]
pub enum ToSwarm<TOutEvent, TInEvent> {
    GenerateEvent(TOutEvent),
    Dial { opts: dial_opts::DialOpts },
    ListenOn { opts: ListenOpts },
    RemoveListener { id: ListenerId },
    NotifyHandler { peer_id: PeerId, handler: NotifyHandler, event: TInEvent },
    NewExternalAddrCandidate(Multiaddr),
    ExternalAddrConfirmed(Multiaddr),
    ExternalAddrExpired(Multiaddr),
    CloseConnection { peer_id: PeerId, connection: CloseConnection },
    NewExternalAddrOfPeer { peer_id: PeerId, address: Multiaddr },
}

/// [K2] Opaque to the verifier (`Clone` and `Default` are written out below the block).
#[verifier::external_body]
#[derive(Debug)]
#[verifier::external_derive] // Verus 0.2026.12 checks derives on opaque types; these stay outside verification, as before
pub struct ExternalAddresses { addresses: Vec<Multiaddr> }
/// [K2] Opaque to the verifier (`Clone` and `Default` are written out below the block).
#[verifier::external_body]
#[derive(Debug)]
#[verifier::external_derive] // Verus 0.2026.12 checks derives on opaque types; these stay outside verification, as before
pub struct ListenAddresses { addresses: HashSet<Multiaddr> }
impl Default for ExternalAddresses {
    #[verifier::external_body]
    fn default() -> Self { ExternalAddresses { addresses: Vec::new() } }
}
impl Default for ListenAddresses {
    #[verifier::external_body]
    fn default() -> Self { ListenAddresses { addresses: HashSet::new() } }
}
} // verus!
impl Default for CloseConnection { fn default() -> CloseConnection { CloseConnection::All } }
impl Clone for ExternalAddresses { fn clone(&self) -> Self { ExternalAddresses { addresses: self.addresses.clone() } } }
impl Clone for ListenAddresses { fn clone(&self) -> Self { ListenAddresses { addresses: self.addresses.clone() } } }

pub type THandler<B> = <B as NetworkBehaviour>::ConnectionHandler;
pub type THandlerInEvent<B> = <THandler<B> as ConnectionHandler>::FromBehaviour;
pub type THandlerOutEvent<B> = <THandler<B> as ConnectionHandler>::ToBehaviour;

pub trait NetworkBehaviour: 'static {
    type ConnectionHandler: ConnectionHandler;
    type ToSwarm: Send + 'static;
    fn handle_pending_inbound_connection(&mut self, _connection_id: ConnectionId, _local_addr: &Multiaddr,
        _remote_addr: &Multiaddr) -> Result<(), ConnectionDenied> { Ok(()) }
    fn handle_established_inbound_connection(&mut self, _connection_id: ConnectionId, peer: PeerId,
        local_addr: &Multiaddr, remote_addr: &Multiaddr) -> Result<THandler<Self>, ConnectionDenied>;
    fn handle_pending_outbound_connection(&mut self, _connection_id: ConnectionId, _maybe_peer: Option<PeerId>,
        _addresses: &[Multiaddr], _effective_role: Endpoint) -> Result<Vec<Multiaddr>, ConnectionDenied> { Ok(vec![]) }
    fn handle_established_outbound_connection(&mut self, _connection_id: ConnectionId, peer: PeerId,
        addr: &Multiaddr, role_override: Endpoint, port_use: PortUse) -> Result<THandler<Self>, ConnectionDenied>;
    fn on_swarm_event(&mut self, event: FromSwarm);
    fn on_connection_handler_event(&mut self, _peer_id: PeerId, _connection_id: ConnectionId, _event: THandlerOutEvent<Self>);
    fn poll(&mut self, cx: &mut Context<'_>) -> Poll<ToSwarm<Self::ToSwarm, THandlerInEvent<Self>>>;
}

pub mod behaviour {
    pub use super::{FromSwarm, ConnectionEstablished, ConnectionClosed, AddressChange, DialFailure};
}

verus! { // [K3-4b] the swarm's events, which the behaviour's verified `on_swarm_event_k3` takes
#[derive(Debug, Clone, Copy)]
pub enum FromSwarm<'a> {
    ConnectionEstablished(ConnectionEstablished<'a>),
    ConnectionClosed(ConnectionClosed<'a>),
    AddressChange(AddressChange<'a>),
    DialFailure(DialFailure<'a>),
    ListenFailure(ListenFailure<'a>),
    NewListener(NewListener),
    NewListenAddr(NewListenAddr<'a>),
    ExpiredListenAddr(ExpiredListenAddr<'a>),
    ListenerError(ListenerError<'a>),
    ListenerClosed(ListenerClosed<'a>),
    NewExternalAddrCandidate(NewExternalAddrCandidate<'a>),
    ExternalAddrConfirmed(ExternalAddrConfirmed<'a>),
    ExternalAddrExpired(ExternalAddrExpired<'a>),
    NewExternalAddrOfPeer(NewExternalAddrOfPeer<'a>),
}
#[derive(Debug, Clone, Copy)]
pub struct ConnectionEstablished<'a> { pub peer_id: PeerId, pub connection_id: ConnectionId, pub endpoint: &'a ConnectedPoint, pub failed_addresses: &'a [Multiaddr], pub other_established: usize }
#[derive(Debug, Clone, Copy)]
pub struct ConnectionClosed<'a> { pub peer_id: PeerId, pub connection_id: ConnectionId, pub endpoint: &'a ConnectedPoint, pub cause: Option<&'a ConnectionError>, pub remaining_established: usize }
#[derive(Debug, Clone, Copy)]
pub struct AddressChange<'a> { pub peer_id: PeerId, pub connection_id: ConnectionId, pub old: &'a ConnectedPoint, pub new: &'a ConnectedPoint }
#[derive(Debug, Clone, Copy)]
pub struct DialFailure<'a> { pub peer_id: Option<PeerId>, pub error: &'a DialError, pub connection_id: ConnectionId }
#[derive(Debug, Clone, Copy)]
pub struct ListenFailure<'a> { pub local_addr: &'a Multiaddr, pub send_back_addr: &'a Multiaddr, pub connection_id: ConnectionId }
#[derive(Debug, Clone, Copy)]
pub struct NewListener { pub listener_id: ListenerId }
#[derive(Debug, Clone, Copy)]
pub struct NewListenAddr<'a> { pub listener_id: ListenerId, pub addr: &'a Multiaddr }
#[derive(Debug, Clone, Copy)]
pub struct ExpiredListenAddr<'a> { pub listener_id: ListenerId, pub addr: &'a Multiaddr }
/// [K3-4b] Opaque to the verifier (`Clone`, `Copy`, `Debug` are written out below the block).
#[verifier::external_body]
pub struct ListenerError<'a> { pub listener_id: ListenerId, pub err: &'a (dyn std::error::Error + 'static) }
/// [K3-4b] Opaque to the verifier (`Clone`, `Copy`, `Debug` are written out below the block).
#[verifier::external_body]
pub struct ListenerClosed<'a> { pub listener_id: ListenerId, pub reason: Result<(), &'a std::io::Error> }
#[derive(Debug, Clone, Copy)]
#[verifier::external_derive] // Verus 0.2026.12 checks derives on opaque types; these stay outside verification, as before
pub struct NewExternalAddrCandidate<'a> { pub addr: &'a Multiaddr }
#[derive(Debug, Clone, Copy)]
#[verifier::external_derive] // Verus 0.2026.12 checks derives on opaque types; these stay outside verification, as before
pub struct ExternalAddrConfirmed<'a> { pub addr: &'a Multiaddr }
#[derive(Debug, Clone, Copy)]
pub struct ExternalAddrExpired<'a> { pub addr: &'a Multiaddr }
#[derive(Debug, Clone, Copy)]
pub struct NewExternalAddrOfPeer<'a> { pub peer_id: PeerId, pub addr: &'a Multiaddr }

/// [K3, T9-call] `addrs.iter().cloned().collect()`: the node's external addresses, as a vector.
#[verifier::external_body]
pub fn external_addrs_k3(addrs: &ExternalAddresses) -> Vec<Multiaddr> {
    addrs.iter().cloned().collect()
}

/// [K3-5, T9-call] `listen.iter().chain(external.iter()).cloned().collect::<Vec<_>>()`: the node's listen addresses,
/// then its external ones, as a vector.
#[verifier::external_body]
pub fn listen_external_addrs_k3(listen: &ListenAddresses, external: &ExternalAddresses) -> Vec<Multiaddr> {
    listen.iter().chain(external.iter()).cloned().collect::<Vec<_>>()
}
} // verus! [K3-4b]
impl<'a> Clone for ListenerError<'a> { fn clone(&self) -> Self { *self } }
impl<'a> Copy for ListenerError<'a> {}
impl<'a> std::fmt::Debug for ListenerError<'a> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("ListenerError").field("listener_id", &self.listener_id).field("err", &self.err).finish()
    }
}
impl<'a> Clone for ListenerClosed<'a> { fn clone(&self) -> Self { *self } }
impl<'a> Copy for ListenerClosed<'a> {}
impl<'a> std::fmt::Debug for ListenerClosed<'a> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("ListenerClosed").field("listener_id", &self.listener_id).field("reason", &self.reason).finish()
    }
}

/// The node's confirmed external addresses, newest first (the crate's `ExternalAddresses`).
impl ExternalAddresses {
    pub fn iter(&self) -> std::slice::Iter<'_, Multiaddr> { self.addresses.iter() }
    pub fn as_slice(&self) -> &[Multiaddr] { &self.addresses }
}
/// The node's listen addresses (the crate's `ListenAddresses`).
impl ListenAddresses {
    pub fn iter(&self) -> std::collections::hash_set::Iter<'_, Multiaddr> { self.addresses.iter() }
}

verus! {
impl ExternalAddresses {
    #[verifier::external_body] // [K3-4b] the address set's own update
    pub fn on_swarm_event(&mut self, event: &FromSwarm) -> bool {
        match event {
            FromSwarm::ExternalAddrConfirmed(ExternalAddrConfirmed { addr }) => {
                if let Some(pos) = self.addresses.iter().position(|a| a == *addr) {
                    self.addresses.remove(pos);
                    self.addresses.insert(0, (*addr).clone());
                    return false;
                }
                self.addresses.insert(0, (*addr).clone());
                if self.addresses.len() > 20 { self.addresses.pop(); }
                true
            }
            FromSwarm::ExternalAddrExpired(ExternalAddrExpired { addr }) => {
                if let Some(pos) = self.addresses.iter().position(|a| a == *addr) {
                    self.addresses.remove(pos);
                    return true;
                }
                false
            }
            _ => false,
        }
    }
}
impl ListenAddresses {
    #[verifier::external_body] // [K3-4b] the address set's own update
    pub fn on_swarm_event(&mut self, event: &FromSwarm) -> bool {
        match event {
            FromSwarm::NewListenAddr(NewListenAddr { addr, .. }) => self.addresses.insert((*addr).clone()),
            FromSwarm::ExpiredListenAddr(ExpiredListenAddr { addr, .. }) => self.addresses.remove(*addr),
            _ => false,
        }
    }
}
} // verus! [K3-4b]

// ---------------------------------------------------------------- the connection-handler side

#[derive(Debug, Clone)]
pub struct SubstreamProtocol<TUpgrade, TInfo = ()> { upgrade: TUpgrade, info: TInfo, timeout: Duration }
impl<TUpgrade, TInfo> SubstreamProtocol<TUpgrade, TInfo> {
    pub fn new(upgrade: TUpgrade, info: TInfo) -> Self { SubstreamProtocol { upgrade, info, timeout: Duration::from_secs(10) } }
    pub fn with_timeout(mut self, timeout: Duration) -> Self { self.timeout = timeout; self }
    pub fn upgrade(&self) -> &TUpgrade { &self.upgrade }
}

#[derive(Debug)]
pub enum StreamUpgradeError<TUpgrErr> { Timeout, Apply(TUpgrErr), NegotiationFailed, Io(std::io::Error) }

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProtocolSupport { Added(HashSet<StreamProtocol>), Removed(HashSet<StreamProtocol>) }

#[derive(Debug)]
pub enum ConnectionHandlerEvent<TConnectionUpgrade, TOutboundOpenInfo, TCustom> {
    OutboundSubstreamRequest { protocol: SubstreamProtocol<TConnectionUpgrade, TOutboundOpenInfo> },
    ReportRemoteProtocols(ProtocolSupport),
    NotifyBehaviour(TCustom),
}

pub trait ConnectionHandler: Send + 'static {
    type FromBehaviour: std::fmt::Debug + Send + 'static;
    type ToBehaviour: std::fmt::Debug + Send + 'static;
    type InboundProtocol: InboundUpgrade<Stream>;
    type OutboundProtocol: OutboundUpgrade<Stream>;
    type InboundOpenInfo: Send + 'static;
    type OutboundOpenInfo: Send + 'static;
    fn listen_protocol(&self) -> SubstreamProtocol<Self::InboundProtocol, Self::InboundOpenInfo>;
    fn connection_keep_alive(&self) -> bool { false }
    fn poll(&mut self, cx: &mut Context<'_>)
        -> Poll<ConnectionHandlerEvent<Self::OutboundProtocol, Self::OutboundOpenInfo, Self::ToBehaviour>>;
    fn poll_close(&mut self, _: &mut Context<'_>) -> Poll<Option<Self::ToBehaviour>> { Poll::Ready(None) }
    fn on_behaviour_event(&mut self, _event: Self::FromBehaviour);
    fn on_connection_event(&mut self, event: handler::ConnectionEvent<Self::InboundProtocol, Self::OutboundProtocol,
        Self::InboundOpenInfo, Self::OutboundOpenInfo>);
}

pub mod handler {
    use super::*;
    pub enum ConnectionEvent<'a, IP: InboundUpgrade<Stream>, OP: OutboundUpgrade<Stream>, IOI = (), OOI = ()> {
        FullyNegotiatedInbound(FullyNegotiatedInbound<IP, IOI>),
        FullyNegotiatedOutbound(FullyNegotiatedOutbound<OP, OOI>),
        AddressChange(AddressChange<'a>),
        DialUpgradeError(DialUpgradeError<OOI, OP>),
        ListenUpgradeError(ListenUpgradeError<IOI, IP>),
        LocalProtocolsChange(ProtocolsChange<'a>),
        RemoteProtocolsChange(ProtocolsChange<'a>),
    }
    pub struct FullyNegotiatedInbound<IP: InboundUpgrade<Stream>, IOI = ()> { pub protocol: IP::Output, pub info: IOI }
    pub struct FullyNegotiatedOutbound<OP: OutboundUpgrade<Stream>, OOI = ()> { pub protocol: OP::Output, pub info: OOI }
    pub struct AddressChange<'a> { pub new_address: &'a Multiaddr }
    pub struct DialUpgradeError<OOI, OP: OutboundUpgrade<Stream>> { pub info: OOI, pub error: StreamUpgradeError<OP::Error> }
    pub struct ListenUpgradeError<IOI, IP: InboundUpgrade<Stream>> { pub info: IOI, pub error: IP::Error }
    #[derive(Debug, Clone)]
    pub enum ProtocolsChange<'a> { Added(ProtocolsAdded<'a>), Removed(ProtocolsRemoved<'a>) }
    #[derive(Debug, Clone)]
    pub struct ProtocolsAdded<'a> { pub(crate) protocols: &'a HashSet<StreamProtocol> }
    #[derive(Debug, Clone)]
    pub struct ProtocolsRemoved<'a> { pub(crate) protocols: &'a HashSet<StreamProtocol> }
}
pub use handler::ProtocolsChange;

/// The remote's supported protocols, as the swarm reports them.
#[derive(Debug, Clone, Default)]
pub struct SupportedProtocols { protocols: HashSet<StreamProtocol> }
impl SupportedProtocols {
    pub fn on_protocols_change(&mut self, change: ProtocolsChange) -> bool {
        match change {
            ProtocolsChange::Added(added) => {
                let mut changed = false;
                for p in added.protocols.iter() { changed |= self.protocols.insert(p.clone()); }
                changed
            }
            ProtocolsChange::Removed(removed) => {
                let mut changed = false;
                for p in removed.protocols.iter() { changed |= self.protocols.remove(p); }
                changed
            }
        }
    }
    pub fn iter(&self) -> std::collections::hash_set::Iter<'_, StreamProtocol> { self.protocols.iter() }
}
