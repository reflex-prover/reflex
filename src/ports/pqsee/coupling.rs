//! StateMatch for one stream epoch. The node's identity and start are immutable.
use vstd::prelude::*;
use crate::protocol::ghost_log_core::{Entry, replay_from, fully_closed, log_inv_from};
use crate::protocol::ghost_log_handle::GLog;
use crate::protocol::ghost_log_local::{wf, routed, lemma_routed_empty};
use crate::protocol::Pqsee::{model::*, safety::*};
use super::io::Channel;
use super::capture::{tcp::Endpoint, tls::Tls as Interpreter, udp::CryptoSink};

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

} // verus!
