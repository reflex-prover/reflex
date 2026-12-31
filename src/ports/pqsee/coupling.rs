//! StateMatch for one stream epoch. The node's identity and start are immutable.
use vstd::prelude::*;
use crate::protocol::ghost_log_core::{Entry, replay_from, fully_closed, log_inv_from};
use crate::protocol::ghost_log_handle::GLog;
use crate::protocol::ghost_log_local::{wf, routed, lemma_routed_empty};
use crate::protocol::Pqsee::{model::*, safety::*};
use super::io::Channel;
use super::capture::{tcp::Endpoint, tls::Tls as Interpreter, udp::CryptoSink, flow::Table, dnsside::{Sides, after, fed}, ike::Request};

verus! {

pub type Log = Seq<Entry<P>>;
pub struct Journal {
    pub log: Tracked<GLog<P>>,
    pub sent: Channel,
    pub received: Channel,
}
impl Journal {
    pub open spec fn state(&self) -> State { replay_from::<P>(self.log@.start(), self.log@@) }
    pub open spec fn closed(&self) -> bool {
        &&& self.log@.consts() == 1 && self.log@.perm() is None
        &&& fully_closed::<P>(self.log@@)
        &&& log_inv_from::<P>(self.log@.start(),self.log@@,1) && wf::<P>(self.log@@)
        &&& routed::<P>(self.log@@)
        &&& safe(self.state())
    }
    pub fn new(Ghost(k): Ghost<Kind>) -> (r:Self)
        ensures r.io_ok(), r.closed(), r.log@.start() == start(k), r.state() == start(k), r.log@@ == seq![],
    {
        let tracked g:GLog<P> = GLog::new_from(start(k),1);
        proof {
            GLog::<P>::lemma_spec_of_from(start(k),seq![],1);
            g.lemma_ok();
            lemma_routed_empty::<P>();
            initial(start(k));
        }
        Self { log:Tracked(g), sent:Channel::new(), received:Channel::new() }
    }
}

pub struct TcpPort { pub core: Endpoint, pub journal: Journal }
pub struct TlsPort { pub core: Interpreter, pub journal: Journal }
pub struct QuicPort { pub core: CryptoSink, pub journal: Journal }
pub struct DnsPort { pub core: Sides, pub journal: Journal }
pub struct FlowPort { pub core: Table, pub journal: Journal }
pub struct IkePort { pub core: Request, pub journal: Journal }

impl TcpPort {
    pub open spec fn tcp_view(&self) -> Tcp {
        Tcp {
            pos: self.core.next as int, // [code]
            seq: self.core.next_seq, // [code]
            lost: self.core.lost, // [code]
            observed: self.journal.state()->Tcp_0.observed, // [replay]
        }
    }
    /// - `observed`: when: at every call boundary. relation: all pending ranges have an observed source.
    pub open spec fn tcp_inv(&self) -> bool {
        &&& self.journal.io_ok()
        &&& self.journal.closed()
        &&& self.journal.state() == State::Tcp(self.tcp_view())
        &&& self.core.well(self.tcp_view().observed)
    }
    pub fn new(seq:Option<u32>) -> (r:Self)
        ensures r.tcp_inv(), r.journal.log@@ == seq![], r.journal.log@.start() == start(Kind::Tcp(seq)),
    {
        Self { core:Endpoint::new(seq), journal:Journal::new(Ghost(Kind::Tcp(seq))) }
    }
}

impl TlsPort {
    pub open spec fn tls_view(&self) -> Tls {
        Tls {
            a: self.core.handshake@[0]@, // [code]
            b: self.core.handshake@[1]@, // [code]
            active: None, // [code]
            at: 0, // [code]
            waiting: false, // [code]
            halted: self.journal.state()->Tls_0.halted, // [mixed: terminal error or stop]
        }
    }
    /// - `halted`: when: on return. relation: stopped implies terminal, I/O can terminate before a stop.
    pub open spec fn tls_inv(&self) -> bool {
        &&& self.journal.io_ok()
        &&& self.journal.closed()
        &&& self.journal.state() == State::Tls(self.tls_view())
        &&& self.core.stopped ==> self.tls_view().halted
    }
    pub fn new() -> (r:Self)
        ensures r.tls_inv(), r.journal.log@@ == seq![], r.journal.log@.start() == start(Kind::Tls),
    {
        Self { core:Interpreter::new(), journal:Journal::new(Ghost(Kind::Tls)) }
    }
}

impl QuicPort {
    pub open spec fn crypto_view(&self) -> Crypto {
        Crypto {
            seen: self.journal.state()->Crypto_0.seen, // [replay]
            prefix: self.journal.state()->Crypto_0.prefix, // [replay]
        }
    }
    /// - `seen`: when: always. relation: exact disjoint coverage beyond the frontier, agreement below it.
    /// - `prefix`: when: always. relation: delivered count, retained header, length, forwarded count and completion.
    pub open spec fn quic_inv(&self) -> bool {
        &&& self.journal.io_ok()
        &&& self.journal.closed()
        &&& self.journal.state() == State::Crypto(self.crypto_view())
        &&& self.core.well(self.crypto_view())
    }
    pub fn new() -> (r:Self)
        ensures r.quic_inv(), r.journal.log@@ == seq![], r.journal.log@.start() == start(Kind::Crypto),
    {
        Self { core:CryptoSink::new(), journal:Journal::new(Ghost(Kind::Crypto)) }
    }
}

/// The code of one side of a DNS stream holds what its history says.
pub open spec fn dns_coupled(core: Sides, d: Dns, client: bool) -> bool {
    let x = dns_side(d, client);
    &&& after(core.of(client), x.all, x.known, client)
    &&& x.given == fed(core.of(client), x.all)
    &&& x.all.len() == 0 ==> forall|known: bool| after(core.of(client), x.all, known, client)
}

impl DnsPort {
    pub open spec fn dns_view(&self) -> Dns {
        Dns {
            client: self.journal.state()->Dns_0.client, // [replay]
            server: self.journal.state()->Dns_0.server, // [replay]
        }
    }
    /// - `client`: when: always. relation: bytes that wait, or the decision on all bytes of the side.
    /// - `server`: when: always. relation: bytes that wait, or the decision on all bytes of the side.
    pub open spec fn dns_inv(&self) -> bool {
        &&& self.journal.io_ok()
        &&& self.journal.closed()
        &&& self.journal.state() == State::Dns(self.dns_view())
        &&& dns_coupled(self.core, self.dns_view(), true)
        &&& dns_coupled(self.core, self.dns_view(), false)
    }
    pub fn new() -> (r:Self)
        ensures r.dns_inv(), r.journal.log@@ == seq![], r.journal.log@.start() == start(Kind::Dns),
    {
        let r = Self { core:Sides::new(), journal:Journal::new(Ghost(Kind::Dns)) };
        proof {
            let e = Seq::<u8>::empty();
            assert(r.dns_view().client == unread() && r.dns_view().server == unread());
            assert forall|known: bool, client: bool| #[trigger] after(r.core.of(client), e, known, client) by {}
            assert(fed(r.core.of(true), e) =~= e && fed(r.core.of(false), e) =~= e);
        }
        r
    }
}

impl FlowPort {
    pub open spec fn flow_view(&self) -> Flow {
        Flow {
            next: self.core.created as int, // [code]
            live: self.journal.state()->Flow_0.live, // [replay]
            calls: self.journal.state()->Flow_0.calls, // [replay]
        }
    }
    /// - `live`: when: always. relation: the streams and facts of the connection, field by field.
    /// - `calls`: when: always. relation: history only, extended by the calls that each step returns.
    pub open spec fn flow_inv(&self) -> bool {
        &&& self.journal.io_ok()
        &&& self.journal.closed()
        &&& self.journal.state() == State::Flow(self.flow_view())
        &&& self.core.well(self.flow_view())
    }
    pub fn new(extended: bool) -> (r:Self)
        ensures r.flow_inv(), r.journal.log@@ == seq![], r.journal.log@.start() == start(Kind::Flow),
    {
        Self { core:Table::new(extended), journal:Journal::new(Ghost(Kind::Flow)) }
    }
}

impl IkePort {
    pub open spec fn ike_view(&self) -> Ike {
        Ike {
            requests: self.journal.state()->Ike_0.requests, // [replay]
            responses: self.journal.state()->Ike_0.responses, // [replay]
            written: self.journal.state()->Ike_0.written, // [replay]
        }
    }
    /// - `requests`: when: always. relation: the code keeps the last one.
    /// - `responses`: when: always. relation: the code keeps the first that accepts, until it is written.
    /// - `written`: when: always. relation: the progress says whether there is a record.
    pub open spec fn ike_inv(&self) -> bool {
        &&& self.journal.io_ok()
        &&& self.journal.closed()
        &&& self.journal.state() == State::Ike(self.ike_view())
        &&& self.core.well(self.ike_view())
    }
    pub fn new() -> (r:Self)
        ensures r.ike_inv(), r.journal.log@@ == seq![], r.journal.log@.start() == start(Kind::Ike),
    {
        Self { core:Request::new(), journal:Journal::new(Ghost(Kind::Ike)) }
    }
}

} // verus!
