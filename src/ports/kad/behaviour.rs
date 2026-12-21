//! Port of rust-libp2p `protocols/kad/src/behaviour.rs` (pinned: third_party/libp2p-kad.lock).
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

//! Implementation of the `Kademlia` network behaviour.

mod test;

use std::{
    collections::{BTreeMap, HashMap, HashSet, VecDeque},
    fmt,
    num::NonZeroUsize,
    task::{Context, Poll, Waker},
    time::Duration,
    vec,
};

use crate::ports::kad::shims::fnv::FnvHashSet;
use crate::ports::kad::shims::libp2p_core::{ConnectedPoint, Endpoint, Multiaddr, transport::PortUse};
use crate::ports::kad::shims::libp2p_identity::PeerId;
use crate::ports::kad::shims::libp2p_swarm::{
    ConnectionDenied, ConnectionHandler, ConnectionId, DialError, ExternalAddresses,
    ListenAddresses, NetworkBehaviour, NotifyHandler, StreamProtocol, THandler, THandlerInEvent,
    THandlerOutEvent, ToSwarm,
    behaviour::{AddressChange, ConnectionClosed, ConnectionEstablished, DialFailure, FromSwarm},
    dial_opts::{self, DialOpts},
};
use crate::ports::kad::shims::thiserror::Error;
use crate::ports::kad::shims::tracing::Level;
use crate::ports::kad::shims::web_time::Instant;
use vstd::prelude::*; // [port, K2]
#[allow(unused_imports)]
use vstd::std_specs::iter::IteratorSpec; // [port, K3] the closest-peers iterator's contract
use crate::ports::kad::shims::web_time::bounded_dur; // [port, K2]
use crate::protocol::Kademlia::{types as spec, node as snode, ghost_log as gl}; // [port, K3]
use crate::ports::kad::surface::views::{peer_rank, record_view, provider_view, model_config}; // [port, K3]
pub(crate) use crate::ports::kad::surface::couple::*; // [A16] the clauses of `inv` that are predicates over the pool, the table and the store
use crate::ports::kad::surface::scope::{dial_premise, swarm_premise}; // [A17] the host's premises of the swarm's events

pub use crate::ports::kad::query::QueryStats;
use crate::ports::kad::{
    K_VALUE,
    addresses::Addresses,
    bootstrap,
    handler::{Handler, HandlerEvent, HandlerIn, HandlerQueryErr, RequestId}, // [fix, KAD-01] `HandlerQueryErr`
    jobs::*,
    kbucket::{self, Distance, KBucketConfig, KBucketsTable, NodeStatus},
    protocol,
    protocol::{ConnectionType, KadPeer, ProtocolConfig},
    query::{Query, QueryConfig, QueryId, QueryPool, QueryPoolState},
    record::{
        self, ProviderRecord, Record,
        store::{self, RecordStore},
    },
};

verus! { // [port, K2] the behaviour state
/// `Behaviour` is a `NetworkBehaviour` that implements the libp2p
/// Kademlia protocol.
pub struct Behaviour<TStore> {
    /// The Kademlia routing table.
    pub(crate) kbuckets: KBucketsTable<kbucket::Key<PeerId>, Addresses>,

    /// The k-bucket insertion strategy.
    pub(crate) kbucket_inserts: BucketInserts,

    /// Configuration of the wire protocol.
    pub(crate) protocol_config: ProtocolConfig,

    /// Configuration of [`RecordStore`] filtering.
    pub(crate) record_filtering: StoreInserts,

    /// The currently active (i.e. in-progress) queries.
    pub(crate) queries: QueryPool,

    /// The currently connected peers.
    ///
    /// This is a superset of the connected peers currently in the routing table.
    pub(crate) connected_peers: FnvHashSet<PeerId>,

    /// Periodic job for re-publication of provider records for keys
    /// provided by the local node.
    pub(crate) add_provider_job: Option<AddProviderJob>,

    /// Periodic job for (re-)replication and (re-)publishing of
    /// regular (value-)records.
    pub(crate) put_record_job: Option<PutRecordJob>,

    /// The TTL of regular (value-)records.
    pub(crate) record_ttl: Option<Duration>,

    /// The TTL of provider records.
    pub(crate) provider_record_ttl: Option<Duration>,

    /// Queued events to return when the behaviour is being polled.
    pub(crate) queued_events: VecDeque<ToSwarm<Event, HandlerIn>>,

    pub(crate) listen_addresses: ListenAddresses,

    pub(crate) external_addresses: ExternalAddresses,

    pub(crate) connections: HashMap<ConnectionId, PeerId>,

    /// See [`Config::caching`].
    pub(crate) caching: Caching,

    pub(crate) local_peer_id: PeerId,

    pub(crate) mode: Mode,
    pub(crate) auto_mode: bool,
    pub(crate) no_events_waker: Option<Waker>,

    /// The record storage.
    pub(crate) store: TStore,

    /// Tracks the status of the current bootstrap.
    pub(crate) bootstrap_status: bootstrap::Status,

    // [port, K3, I] the ghost log and the view state the code does not keep (coupling.md §2, §5); the
    // fields from `gnext_seq` to `goutputs` stand in for views that later K3 steps tie to the code (requests,
    // queries, outputs); `gtouched`: the buckets the log has changed (the spec's table has only those)
    pub(crate) glog: Tracked<crate::protocol::ghost_log_handle::GLog<gl::KadNodeP>>, // [A21] changed only through the handle's operations
    pub(crate) gcfg: Ghost<spec::Config>,
    pub(crate) gnow: Ghost<nat>,
    pub(crate) gtab: Ghost<KBucketsTable<kbucket::Key<PeerId>, Addresses>>, // [port, K3, I] the table the log has reached
    // [A24, KIO] the I/O records (`surface/io.rs`): every message put on a way out to a handler, with its packet
    // (extended by `hand_out` and `park_recorded` only), and every event a handler handed in (extended by
    // `on_connection_handler_event_k3` only)
    pub(crate) gsent: Tracked<crate::protocol::ghost_log_io::IoRec<crate::ports::kad::surface::io::Out>>,
    pub(crate) grecvd: Tracked<crate::protocol::ghost_log_io::IoRec<crate::ports::kad::surface::inputs::Input>>,
}

broadcast use { // [port, K3]
    crate::protocol::ghost_log_handle::GLog::lemma_spec_of_from, // [A21] a handle is its start state, records and constants
    crate::protocol::Kademlia::ghost_log::lemma_local_seg_grows, crate::protocol::Kademlia::ghost_log::lemma_full_seg_grows, // [H] a segment extends the log
    crate::ports::kad::surface::views::axiom_ticks_nonneg, crate::ports::kad::shims::web_time::axiom_instant_add,
    crate::ports::kad::surface::views::axiom_views_injective, crate::ports::kad::shims::std_specs::axiom_from_iterator_ensures,
    crate::ports::kad::surface::views::axiom_key_of_kb, crate::ports::kad::kbucket::axiom_into_kb_key,
    crate::ports::kad::kbucket::axiom_borrow_record_key, crate::ports::kad::record::axiom_into_key_refl,
    // [outputs] a queued message's record, and the queue's, stay as the log grows
    crate::ports::kad::surface::transport::lemma_sent_ok_grows, crate::ports::kad::surface::transport::lemma_queue_ok_grows,
    crate::protocol::Kademlia::ghost_log::lemma_recorded_grows,
    // [IOMatch-in] the packets the log consumed, against the input record, as the log grows
    crate::ports::kad::surface::inputs::lemma_local_seg_quiet, crate::ports::kad::surface::inputs::lemma_full_seg_quiet,
    crate::ports::kad::surface::inputs::lemma_full_seg_recv_ok, crate::ports::kad::surface::inputs::lemma_recv_ok_quiet,
    crate::ports::kad::surface::inputs::lemma_recv_ok_more,
    crate::ports::kad::surface::io::lemma_tx_ok_grows, // [A24, KIO] the send record against the log, as the log grows
    crate::ports::hash_wf::group_tables_wf}; // group_tables_wf: [trusted, Verus 0.2026.12] see ports/hash_wf.rs

impl<TStore: RecordStore> Behaviour<TStore> {
    /// [port, K3] The node's rank.
    pub closed spec fn gid(&self) -> spec::PeerId { peer_rank(self.local_peer_id) }

    // [H 2026-10-15] The spec fields the code keeps no copy of are read from the replay of the ghost
    // log, the node's only history (the method's H; raft-rs's H1, Mako's): the request counter, the
    // pending and issued requests, the outputs, the manual peers, and the buckets the log has touched
    // (the spec table's domain). They were six ghost caches before.
    pub closed spec fn gnext_seq(&self) -> nat { gl::replay(self.gid(), self.glog@@).next_seq }
    pub closed spec fn gpending(&self) -> Map<nat, spec::Request> { gl::replay(self.gid(), self.glog@@).pending }
    pub closed spec fn gissued(&self) -> Map<nat, spec::Request> { gl::replay(self.gid(), self.glog@@).issued }
    pub closed spec fn goutputs(&self) -> Seq<spec::Output> { gl::replay(self.gid(), self.glog@@).outputs }
    pub closed spec fn gmanual(&self) -> Set<spec::PeerId> { gl::replay(self.gid(), self.glog@@).manual }
    pub closed spec fn gtouched(&self) -> Set<nat> { gl::replay(self.gid(), self.glog@@).table.dom() }
    // [StateMatch format, coupling.md §20] the spec's table, read from the replay; `tie_table` ties it to the logged
    // table `gtab` and through it to the live one
    pub closed spec fn gtable(&self) -> Map<nat, spec::Bucket> { gl::replay(self.gid(), self.glog@@).table }
    // [ghost-mirrors 2026-11-09] the stored records' provenance (origin, hops), which the code's `Record` lacks: read
    // from the replay's store as well (the mirror field `grec` until then; contract-framework §8.3)
    // [ghost-mirrors 2026-11-09] the spec's queries, read from the replay (the mirror field `gqueries` until then): a
    // pool query's candidates, paths, owner and acknowledgements are the pool's there (the invariant's
    // `queries_view`), the rest is what the log recorded
    pub closed spec fn gqueries_of(&self) -> Map<spec::QueryId, spec::Query> { gl::replay(self.gid(), self.glog@@).queries }
    pub closed spec fn grec_of(&self) -> Map<spec::Key, (Option<nat>, nat)> {
        let st = gl::replay(self.gid(), self.glog@@).store;
        Map::new(st.dom(), |k: spec::Key| (st[k].origin, st[k].hops))
    }

    /// [port, K4] The node's ghost log.
    pub closed spec fn log_of(&self) -> Seq<gl::Entry> { self.glog@@ }

    /// [A24, KIO] The send record: every message put on a way out to a handler, with its packet (`surface/io.rs`).
    pub closed spec fn sent_of(&self) -> Seq<crate::ports::kad::surface::io::Out> { self.gsent@@ }

    /// [A24, KIO] The receive record: every event a handler handed in, with its source.
    pub closed spec fn recvd_of(&self) -> Seq<crate::ports::kad::surface::inputs::Input> { self.grecvd@@ }

    /// [A24, KIO] The event `tok` is the last one handed in (the entry crossed it).
    pub(crate) open spec fn handed(&self, tok: crate::ports::kad::surface::inputs::Input) -> bool {
        self.grecvd@@.len() > 0 && self.grecvd@@.last() == tok
    }

    /// [port, K3] How the behaviour reads as the spec's node (coupling.md §2). [A16] The definition is
    /// generated from `surface/view_schema.json` (`surface/views_gen.rs`, `node_view_body`) and read as
    /// `docs/ghost-log/libp2p/views.md`; this wrapper stays because public contracts name it.
    pub closed spec fn node_view(&self) -> snode::Node { self.node_view_body() }

    /// [port, K3] The handler-boundary invariant: the K2 bounds, the log refines the spec and is closed,
    /// it replays to the view, and the routing table's local key is the node's. [A16] The clauses are
    /// `surface/couple.rs`'s `inv_body`; this wrapper stays because public contracts name it.
    #[verifier::prophetic] // [port, K3] the pool's invariant reads its fixed iterators' backlogs
    pub closed spec fn inv(&self) -> bool { self.inv_body() }
}

impl<TStore: RecordStore> Behaviour<TStore> {

    /// [port, K3] The reply `find_closest_local_peers` gives from this table for a target with hashed bytes `kb`: the
    /// schedule's walk (`kbucket::sched`, verified), each bucket sorted by distance (`ClosestIter`), without the requester
    /// `src`, its first `n` (`reply.rs`). The schedule follows the target's distance from the node (KG1) and a table
    /// key's bytes are its peer's hash, so the ranks of the replied peer ids are the walked entries.
    pub closed spec fn closest_of(&self, kb: kbucket::KeyBytes, src: spec::PeerId, n: nat) -> Seq<spec::PeerId> {
        let key = crate::ports::kad::surface::views::key_of_kb(kb);
        crate::ports::kad::reply::reply(kbucket::sched(crate::ports::kad::reply::sched_dist(self.gid(), key)),
            |b: nat| self.kbuckets.bucket_view(b as int), key, src, n)
    }

    /// [port, K3] The model instance's constants.
    pub closed spec fn model_cfg(&self) -> spec::Config { self.gcfg@ }

    /// [port, K3] The logged table is the live one (after `catch_up`, `log_lookup`, `log_maint`).
    pub closed spec fn caught_up(&self) -> bool { self.gtab@ == self.kbuckets }

    /// [port, K3] The serving arms' obligation, at the node: once the live table is logged, the reply
    /// `find_closest_local_peers` gives is a valid list of closer peers for the spec's node (KG16).
    pub proof fn lemma_serves_closest(&self, kb: kbucket::KeyBytes, src: spec::PeerId)
        requires self.inv(), self.caught_up(),
        ensures crate::protocol::Kademlia::routing::closest_reply(self.model_cfg(), self.node_view(),
            crate::ports::kad::surface::views::key_of_kb(kb), self.closest_of(kb, src, 20), src),
    {
        reveal(table_inv);
        let key = crate::ports::kad::surface::views::key_of_kb(kb);
        let s = self.node_view();
        let tv = |b: nat| self.kbuckets.bucket_view(b as int);
        assert forall|b: nat| b < 256 implies #[trigger] crate::protocol::Kademlia::routing::bkt(s, b) == tv(b) by {
            lemma_bkt_table_of(s, self.gtouched(), self.gtab@, b);
        }
        assert forall|b: nat| b >= 256 implies #[trigger] crate::protocol::Kademlia::routing::bkt(s, b)
            == crate::protocol::Kademlia::routing::empty_bucket() by {
            assert(!self.gtouched().contains(b));
        }
        assert forall|b: nat| b < 256 implies kbucket::placed(#[trigger] tv(b), s.id, b) by {
            self.kbuckets.lemma_placed(b as int);
        }
        crate::ports::kad::reply::lemma_code_reply(self.gcfg@, s, key, src, tv);
    }

    /// [port, K3] `new` is `self` after a walk over its buckets in which each applied its pending candidate at most (what
    /// the application's `kbuckets()`/`kbucket()` do to the table, after they return).
    pub closed spec fn walked(&self, new: &Self) -> bool {
        &&& *new == (Behaviour { kbuckets: new.kbuckets, ..*self })
        &&& new.kbuckets.spec_local_key() == self.kbuckets.spec_local_key()
        &&& new.kbuckets.spec_bucket_size() == self.kbuckets.spec_bucket_size()
        &&& new.kbuckets.num_buckets() == self.kbuckets.num_buckets()
        &&& forall|j: int| 0 <= j < 256 ==> #[trigger] kbucket::bucket_maint(self.kbuckets.bucket_at(j), new.kbuckets.bucket_at(j))
    }

    /// [fix, KAD-15] The node view provides key `kv` when the node's own provider record for it is stored.
    proof fn lemma_provides(&self, kv: spec::Key)
        requires self.store.providers_view().contains_key((kv, self.gid())),
        ensures self.node_view().provided.contains_key(kv),
    {
        let id = self.gid();
        let pv = self.store.providers_view();
        assert(pv.dom().filter(|kp: (spec::Key, spec::PeerId)| kp.1 == id).contains((kv, id)));
    }

    /// [port, K3] The application's walks keep the invariant: the next entry point that touches the table logs them.
    pub proof fn lemma_walked_inv(&self, new: &Self)
        requires self.inv(), self.walked(new),
        ensures new.inv(),
    {
        lemma_live_walk(self.gtab@, self.kbuckets, new.kbuckets);
        assert(new.node_view() == self.node_view());
    }

}

impl<TStore: RecordStore> Behaviour<TStore> {

    /// [port, K4] The node's configuration (the model's).
    pub closed spec fn cfg_of(&self) -> spec::Config { self.gcfg@ }

    /// [IOMatch-app] The node's own key (the routing table's local key, which `inv` makes the node's hash).
    pub closed spec fn own_key(&self) -> spec::Key {
        crate::ports::kad::surface::views::key_of_kb(kbucket::into_kb(self.kbuckets.spec_local_key()))
    }

    /// [A20-8] What the invariant certifies of the log, for the run model (`ports/kad/exec_bridge.rs`): it refines the
    /// node's spec from its identity and no segment is open.
    pub proof fn lemma_exec_cert(&self)
        requires self.inv(),
        ensures gl::log_inv(self.cfg_of(), self.gid(), self.log_of()), gl::fully_closed(self.log_of()),
    {
    }

    /// [A24, KIO] What the invariant says of the send record, for the run model: every message put on a way out, with
    /// its packet, is a `Send` of the log from this node.
    pub proof fn lemma_exec_io(&self)
        requires self.inv(),
        ensures crate::ports::kad::surface::io::tx_ok(self.gid(), self.sent_of(), self.log_of()),
    {
    }

    /// [A24, KIO] What the invariant says of the receive record: every packet the log has a segment consume, an event
    /// handed in reads as.
    pub proof fn lemma_exec_recv(&self)
        requires self.inv(),
        ensures crate::ports::kad::surface::inputs::recv_ok(self.gid(), self.recvd_of(), self.log_of()),
    {
    }

    /// [K4] THE PORT'S COMPOSITION: N behaviours (the unmodified rust-libp2p Kademlia code, ported), each with its
    /// invariant (which every verified entry point keeps), the identities the model's index space (KG1: the nodes'
    /// ranks are 0..N), one configuration, run under a schedule under which every consumed packet had been sent in
    /// time: their ghost logs form a behavior of the distributed Kademlia model, so the spec's distributed theorems
    /// (`protocol::Kademlia::compose`) hold of them.
    pub proof fn theorem_port_compose(c: spec::Config, bs: Seq<Self>, sched: Seq<int>)
        requires
            bs.len() == c.n,
            forall|i: int| 0 <= i < c.n ==> (#[trigger] bs[i]).inv() && bs[i].gid() == i as nat && bs[i].cfg_of() == c,
            crate::protocol::Kademlia::compose::sched_ok(c, bs.map_values(|b: Self| b.log_of()), sched),
            crate::protocol::Kademlia::compose::causal(c, bs.map_values(|b: Self| b.log_of()), sched),
        ensures ({
            let logs = bs.map_values(|b: Self| b.log_of());
            crate::protocol::Kademlia::dist::is_behavior(c, crate::protocol::Kademlia::compose::behavior_of(c, logs, sched),
                crate::protocol::Kademlia::compose::steps_of(logs, sched))
        }),
    {
        let logs = bs.map_values(|b: Self| b.log_of());
        assert forall|i: int| 0 <= i < c.n implies gl::log_inv(c, i as nat, #[trigger] logs[i]) && gl::fully_closed(logs[i]) by {
            assert(bs[i].inv());
        }
        crate::protocol::Kademlia::compose::theorem_compose(c, logs, sched);
    }

    /// [A18-4] THE PORT'S RUN THEOREM: the same N behaviours, in a run that meets the per-packet contracts of
    /// `ghost_log_run::run_ok` (each node runs one call at a time; every packet a segment consumed was emitted to
    /// that node by a segment that began earlier; with `delta`, consumed in time, `timely_log`), have a schedule
    /// that runs every closed segment once and forms a behavior of the distributed model. No premise over the
    /// whole schedule and no relation between the nodes' clocks is left.
    pub proof fn theorem_port_run(c: spec::Config, bs: Seq<Self>, stamp: Seq<Seq<int>>) -> (sched: Seq<int>)
        requires
            bs.len() == c.n,
            forall|i: int| 0 <= i < c.n ==> (#[trigger] bs[i]).inv() && bs[i].gid() == i as nat && bs[i].cfg_of() == c,
            crate::protocol::ghost_log_run::run_ok::<crate::protocol::Kademlia::ghost_log::KadNodeP>(c,
                bs.map_values(|b: Self| b.log_of()), stamp),
        ensures ({
            let logs = bs.map_values(|b: Self| b.log_of());
            &&& forall|i: int| 0 <= i < c.n ==> #[trigger] crate::protocol::Kademlia::compose::count(sched, i, sched.len() as int)
                    == crate::protocol::Kademlia::compose::nsegs(logs[i])
            &&& crate::protocol::Kademlia::dist::is_behavior(c, crate::protocol::Kademlia::compose::behavior_of(c, logs, sched),
                    crate::protocol::Kademlia::compose::steps_of(logs, sched))
        }),
    {
        let logs = bs.map_values(|b: Self| b.log_of());
        assert forall|i: int| 0 <= i < c.n implies gl::log_inv(c, i as nat, #[trigger] logs[i]) && gl::fully_closed(logs[i]) by {
            assert(bs[i].inv());
        }
        crate::protocol::Kademlia::compose::theorem_run(c, logs, stamp)
    }

}

pub(crate) proof fn lemma_own_insert(pv: Map<(spec::Key, spec::PeerId), ProviderRecord>, id: spec::PeerId, k: spec::Key,
    p: spec::PeerId, r: ProviderRecord)
    requires own_ok(pv, id), p != id || r.expires is None,
    ensures own_ok(pv.insert((k, p), r), id),
{
    reveal(own_ok);
    assert forall|k2: spec::Key| #[trigger] pv.insert((k, p), r).contains_key((k2, id)) implies pv.insert((k, p), r)[(k2, id)].expires is None by {
        if (k2, id) != (k, p) { assert(pv.contains_key((k2, id))); }
    }
}

pub(crate) proof fn lemma_own_remove(pv: Map<(spec::Key, spec::PeerId), ProviderRecord>, id: spec::PeerId, kp: (spec::Key, spec::PeerId))
    requires own_ok(pv, id),
    ensures own_ok(pv.remove(kp), id),
{
    reveal(own_ok);
    assert forall|k2: spec::Key| #[trigger] pv.remove(kp).contains_key((k2, id)) implies pv.remove(kp)[(k2, id)].expires is None by {
        assert(pv.contains_key((k2, id)));
    }
}

/// [port, K7-2] `next` keeps the finished paths ready: a path it finishes is ready, a finished path stays as it was.
pub(crate) proof fn lemma_paths_ready_after(pq0: Query, pq1: Query, p: Option<PeerId>)
    requires paths_ready(pq0), pq1.keeps(&pq0), crate::ports::kad::query::paths_after(pq0, pq1, p),
    ensures paths_ready(pq1),
{
    if pq1.is_disjoint() {
        assert forall|i: int| 0 <= i < pq1.npaths() && #[trigger] pq1.path_done(i)
            implies crate::protocol::Kademlia::lookup_defs::ready(pq1.path_cands(i), pq1.spec_num_results(),
                crate::ports::kad::surface::views::key_of_kb(pq1.spec_target())) by {
            assert(crate::ports::kad::query::path_after(pq0, pq1, i, pq1.contact_path(p, i)));
            if pq0.path_done(i) { assert(pq1.path_cands(i) == pq0.path_cands(i)); }
        }
    }
}

/// [port, K7-2] No path finished, and the finished paths are as they were.
pub(crate) open spec fn done_kept(q0: Query, q1: Query) -> bool {
    forall|i: int| 0 <= i < q1.npaths() ==> #[trigger] kept_at(q0, q1, i)
}

pub(crate) open spec fn kept_at(q0: Query, q1: Query, i: int) -> bool {
    q1.path_done(i) == q0.path_done(i) && (q0.path_done(i) ==> q1.path_cands(i) == q0.path_cands(i))
}

/// [port, K7-2] A change that finishes no path and leaves the finished paths as they were keeps them ready.
pub(crate) proof fn lemma_paths_ready_frame(pq0: Query, pq1: Query)
    requires
        paths_ready(pq0), pq1.is_disjoint() == pq0.is_disjoint(), pq1.npaths() == pq0.npaths(),
        pq1.spec_num_results() == pq0.spec_num_results(), pq1.spec_target() == pq0.spec_target(),
        done_kept(pq0, pq1),
    ensures paths_ready(pq1),
{
    if pq1.is_disjoint() {
        assert forall|i: int| 0 <= i < pq1.npaths() && #[trigger] pq1.path_done(i)
            implies crate::protocol::Kademlia::lookup_defs::ready(pq1.path_cands(i), pq1.spec_num_results(),
                crate::ports::kad::surface::views::key_of_kb(pq1.spec_target())) by {
            assert(kept_at(pq0, pq1, i));
            assert(pq0.path_done(i));
        }
    }
}

/// [port, K7-2] Queries with the same views read the same with a ghost record.
pub(crate) proof fn lemma_view_frame(q0: Query, q1: Query, mq: spec::Query)
    requires q1.same_paths(&q0), q1.looks_up() == q0.looks_up(), q1.cands() == q0.cands(),
        acks_of(q1.spec_info()) == acks_of(q0.spec_info()),
    ensures query_view(q1, mq) == query_view(q0, mq),
{
    assert(query_view(q1, mq).paths =~= query_view(q0, mq).paths);
}

/// [port, K3-4b] Query `q1` was `q0`: if it is a lookup that has not finished, `q0` was one, and `q1` waits for no
/// candidate `q0` did not wait for.
#[verifier::prophetic]
pub(crate) open spec fn shrinks(q0: Query, q1: Query) -> bool {
    q1.looks_up() && !q1.spec_finished() ==> {
        &&& q0.looks_up() && !q0.spec_finished()
        &&& forall|p: spec::PeerId| #[trigger] q1.cands().contains_key(p) && crate::protocol::Kademlia::lookup::awaiting(q1.cands()[p])
                ==> q0.cands().contains_key(p) && crate::protocol::Kademlia::lookup::awaiting(q0.cands()[p])
    }
}

/// [port, K3-4b] `waits_ok` carried from `p0` to `p1`: a pending request leaves only when no lookup waits for its
/// peer any more, and each query either satisfies `waits_q` outright or waits for no new candidate.
pub(crate) proof fn lemma_waits(p0: QueryPool, p1: QueryPool, pend0: Map<nat, spec::Request>, pend1: Map<nat, spec::Request>)
    requires
        waits_ok(p0, pend0),
        forall|seq: nat| #[trigger] pend0.contains_key(seq) ==> (pend1.contains_key(seq) && pend1[seq] == pend0[seq])
            || !waited(p1, pend0[seq].query, pend0[seq].peer),
        forall|q: QueryId| #[trigger] p1.pool().contains_key(q) ==> waits_q(p1.pool()[q], q.idx(), pend1)
            || (p0.pool().contains_key(q) && shrinks(p0.pool()[q], p1.pool()[q])),
    ensures waits_ok(p1, pend1),
{
    reveal(waits_ok);
    assert forall|q: QueryId| #[trigger] p1.pool().contains_key(q) implies waits_q(p1.pool()[q], q.idx(), pend1) by {
        if !waits_q(p1.pool()[q], q.idx(), pend1) {
            let q0 = p0.pool()[q];
            let q1 = p1.pool()[q];
            assert(waits_q(q0, q.idx(), pend0));
            assert forall|p: spec::PeerId| #[trigger] q1.cands().contains_key(p)
                && crate::protocol::Kademlia::lookup::awaiting(q1.cands()[p]) implies has_req(pend1, q.idx(), p) by {
                assert(q0.cands().contains_key(p));
                let seq = choose|seq: nat| #[trigger] pend0.contains_key(seq) && pend0[seq].query == q.idx()
                    && pend0[seq].peer == p && crate::protocol::Kademlia::lookup_defs::lookup_kind(pend0[seq].kind);
                assert(waited(p1, q.idx(), p));
                assert(pend1.contains_key(seq));
            }
        }
    }
}

/// [port, K3-4b] `waits_ok` after a query is filed again as a publication (`continue_fixed`).
pub(crate) proof fn lemma_waits_refile(p0: QueryPool, p1: QueryPool, id: QueryId, pend: Map<nat, spec::Request>)
    requires
        waits_ok(p0, pend),
        p1.pool().dom() == p0.pool().dom().insert(id),
        forall|q: QueryId| q != id && #[trigger] p0.pool().contains_key(q) ==> p1.pool()[q] == p0.pool()[q],
        !p1.pool()[id].looks_up(),
    ensures waits_ok(p1, pend),
{
    assert forall|q: QueryId| #[trigger] p1.pool().contains_key(q) implies waits_q(p1.pool()[q], q.idx(), pend)
        || (p0.pool().contains_key(q) && shrinks(p0.pool()[q], p1.pool()[q])) by {}
    lemma_waits(p0, p1, pend, pend);
}

/// [port, K3-4b] A step of `QueryPool::poll` waits for no new candidate.
pub(crate) proof fn lemma_shrinks_advanced(q0: Query, q1: Query)
    requires crate::ports::kad::query::advanced(q0, q1),
    ensures shrinks(q0, q1),
{
}

/// [port, K3-4b] `waits_ok` with the requests of query `m` cancelled, the pool not holding `m`.
pub(crate) proof fn lemma_waits_cancel(pool: QueryPool, pend: Map<nat, spec::Request>, m: spec::QueryId)
    requires waits_ok(pool, pend), pool.at(m) is None,
    ensures waits_ok(pool, snode::cancel(pend, m)),
{
    let pend1 = snode::cancel(pend, m);
    assert forall|seq: nat| #[trigger] pend.contains_key(seq) implies (pend1.contains_key(seq) && pend1[seq] == pend[seq])
        || !waited(pool, pend[seq].query, pend[seq].peer) by {
        if !pend1.contains_key(seq) {
            assert forall|q: QueryId| #[trigger] pool.pool().contains_key(q) implies q.idx() != m by { pool.lemma_at(q); }
        }
    }
    lemma_waits(pool, pool, pend, pend1);
}

/// [port, K3-4b] Some lookup of the pool, the spec's query `m`, that has not finished waits for `p`.
#[verifier::prophetic]
pub(crate) open spec fn waited(pool: QueryPool, m: nat, p: spec::PeerId) -> bool {
    exists|q: QueryId| #[trigger] pool.pool().contains_key(q) && q.idx() == m && pool.pool()[q].looks_up()
        && !pool.pool()[q].spec_finished() && pool.pool()[q].cands().contains_key(p)
        && crate::protocol::Kademlia::lookup::awaiting(pool.pool()[q].cands()[p])
}

/// [port, K3-5] A publication in its second phase with nothing emitted, no acknowledgement and no PUT_VALUE request yet.
#[verifier::prophetic]
pub(crate) open spec fn fresh_put(pq: Query, m: nat, issued: Map<nat, spec::Request>) -> bool {
    &&& pq.emitted() == Set::<PeerId>::empty() && acks_of(pq.spec_info()) == Set::<spec::PeerId>::empty()
    &&& forall|seq: nat| #[trigger] issued.contains_key(seq) && issued[seq].query == m ==> !(issued[seq].kind is Put)
}

/// [port, K3-5] `puts_ok` carried over: the pending requests shrink, the issued ones stay, and every publication in its
/// second phase is one of `p0`'s with the same info and emitted targets, or a fresh one.
pub(crate) proof fn lemma_puts_frame(p0: QueryPool, p1: QueryPool, pend0: Map<nat, spec::Request>, pend1: Map<nat, spec::Request>,
    iss: Map<nat, spec::Request>)
    requires
        puts_ok(p0, pend0, iss),
        forall|seq: nat| #[trigger] pend1.contains_key(seq) ==> pend0.contains_key(seq) && pend1[seq] == pend0[seq],
        forall|q: QueryId| #[trigger] p1.pool().contains_key(q)
            && (p1.pool()[q].spec_info() matches QueryInfo::PutRecord { phase: PutRecordPhase::PutRecord { .. }, .. })
            ==> (p0.pool().contains_key(q) && p1.pool()[q].spec_info() == p0.pool()[q].spec_info()
                    && p1.pool()[q].emitted() == p0.pool()[q].emitted())
                || fresh_put(p1.pool()[q], q.idx(), iss),
    ensures puts_ok(p1, pend1, iss),
{
    reveal(puts_ok);
    assert forall|q: QueryId| #[trigger] p1.pool().contains_key(q)
        && (p1.pool()[q].spec_info() matches QueryInfo::PutRecord { phase: PutRecordPhase::PutRecord { .. }, .. })
        implies put_targets_ok(p1.pool()[q], q.idx(), pend1, iss) by {
        let pq = p1.pool()[q];
        let m = q.idx();
        if p0.pool().contains_key(q) && pq.spec_info() == p0.pool()[q].spec_info() && pq.emitted() == p0.pool()[q].emitted() {
            assert(put_targets_ok(p0.pool()[q], m, pend0, iss));
            assert forall|seq: nat| #[trigger] pend1.contains_key(seq) && pend1[seq].query == m && pend1[seq].kind is Put
                implies !acks_of(pq.spec_info()).contains(pend1[seq].peer) by {
                assert(pend0.contains_key(seq));
            }
        } else {
            assert(pq.emitted().map(|p: PeerId| peer_rank(p)) =~= Set::<spec::PeerId>::empty());
        }
    }
}

/// [port, K3-5] `puts_ok` with fewer pending requests.
pub(crate) proof fn lemma_puts_sub(pool: QueryPool, pend0: Map<nat, spec::Request>, pend1: Map<nat, spec::Request>,
    iss: Map<nat, spec::Request>)
    requires
        puts_ok(pool, pend0, iss),
        forall|seq: nat| #[trigger] pend1.contains_key(seq) ==> pend0.contains_key(seq) && pend1[seq] == pend0[seq],
    ensures puts_ok(pool, pend1, iss),
{
    lemma_puts_frame(pool, pool, pend0, pend1, iss);
}

/// [port, K3] `announce_ok` carried over to a pool whose queries keep their infos, or are new and announce nothing
/// else than the node.
pub(crate) proof fn lemma_announce_frame(p0: QueryPool, p1: QueryPool, me: PeerId)
    requires
        announce_ok(p0, me),
        forall|q: QueryId| #[trigger] p1.pool().contains_key(q) ==> (p0.pool().contains_key(q) && p1.pool()[q].spec_info() == p0.pool()[q].spec_info())
            || announced(p1.pool()[q].spec_info(), me),
    ensures announce_ok(p1, me),
{
    reveal(announce_ok);
    assert forall|q: QueryId| #[trigger] p1.pool().contains_key(q) implies announced(p1.pool()[q].spec_info(), me) by {
        if p0.pool().contains_key(q) && p1.pool()[q].spec_info() == p0.pool()[q].spec_info() {
            assert(p0.pool().contains_key(q));
        }
    }
}

/// [port, K7-1] A pool whose bootstrap queries were bootstrap queries of `p0`, under a count no lower, keeps `boot_ok`.
pub(crate) proof fn lemma_boot_ok(p0: QueryPool, s0: bootstrap::Status, p1: QueryPool, s1: bootstrap::Status)
    requires
        boot_ok(p0, s0), s0.requests() <= s1.requests(),
        forall|q: QueryId| #[trigger] p1.pool().contains_key(q) && p1.pool()[q].spec_info() is Bootstrap
            ==> p0.pool().contains_key(q) && p0.pool()[q].spec_info() is Bootstrap,
    ensures boot_ok(p1, s1),
{
    reveal(boot_ok);
    assert(boot_set(p1).subset_of(boot_set(p0)));
    vstd::set_lib::lemma_len_subset(boot_set(p1), boot_set(p0));
}

/// [port, K7-1] `boot_ok` with room for one more: a bootstrap query the pool has just handed back is still counted.
#[verifier::opaque]
pub(crate) open spec fn boot_room(pool: QueryPool, st: bootstrap::Status) -> bool {
    boot_set(pool).finite() && boot_set(pool).len() + 1 <= st.requests()
}

/// [port, K7-1] The pool hands back bootstrap query `qid` (the others keep their kinds): it is still counted.
pub(crate) proof fn lemma_boot_room(p0: QueryPool, s0: bootstrap::Status, p1: QueryPool, s1: bootstrap::Status, qid: QueryId)
    requires
        boot_ok(p0, s0), s0.requests() <= s1.requests(),
        p0.pool().contains_key(qid), p0.pool()[qid].spec_info() is Bootstrap, !p1.pool().contains_key(qid),
        forall|q: QueryId| #[trigger] p1.pool().contains_key(q) && p1.pool()[q].spec_info() is Bootstrap
            ==> p0.pool().contains_key(q) && p0.pool()[q].spec_info() is Bootstrap,
    ensures boot_room(p1, s1), boot_ok(p1, s1),
{
    reveal(boot_ok);
    reveal(boot_room);
    assert(boot_set(p1).subset_of(boot_set(p0).remove(qid)));
    assert(boot_set(p0).contains(qid));
    vstd::set_lib::lemma_len_subset(boot_set(p1), boot_set(p0).remove(qid));
}

/// [port, K7-1] A count with room counts at least one.
pub(crate) proof fn lemma_boot_room_pos(p: QueryPool, s: bootstrap::Status)
    requires boot_room(p, s),
    ensures s.requests() > 0,
{
    reveal(boot_room);
}

/// [port, K7-1] Whether a lookup was reported depends on the outputs only.
pub(crate) proof fn lemma_reported_outputs(v: snode::Node, outs0: Seq<spec::Output>, m: spec::QueryId)
    requires v.outputs == outs0,
    ensures snode::reported(v, m) == (exists|j: int| 0 <= j < outs0.len() && snode::closest_of(#[trigger] outs0[j], m)),
{
}

/// [port, K7-1] A bootstrap just counted (`on_started`) has room in the count.
pub(crate) proof fn lemma_boot_started(p: QueryPool, s0: bootstrap::Status, s1: bootstrap::Status)
    requires boot_ok(p, s0), s1.requests() == s0.requests() + 1,
    ensures boot_room(p, s1),
{
    reveal(boot_ok);
    reveal(boot_room);
}

/// [port, K7-1] A counted bootstrap query back in the pool (its next phase), or counted no more (`on_finish`).
pub(crate) proof fn lemma_boot_back(p1: QueryPool, s1: bootstrap::Status, p2: QueryPool, s2: bootstrap::Status, qid: QueryId)
    requires
        boot_room(p1, s1), !p1.pool().contains_key(qid),
        forall|q: QueryId| #[trigger] p2.pool().contains_key(q) && p2.pool()[q].spec_info() is Bootstrap && q != qid
            ==> p1.pool().contains_key(q) && p1.pool()[q].spec_info() is Bootstrap,
        s2.requests() + (if p2.pool().contains_key(qid) { 0int } else { 1int }) >= s1.requests(),
    ensures boot_ok(p2, s2),
{
    reveal(boot_ok);
    reveal(boot_room);
    if p2.pool().contains_key(qid) {
        assert(boot_set(p2).subset_of(boot_set(p1).insert(qid)));
        vstd::set_lib::lemma_len_subset(boot_set(p2), boot_set(p1).insert(qid));
    } else {
        assert(boot_set(p2).subset_of(boot_set(p1)));
        vstd::set_lib::lemma_len_subset(boot_set(p2), boot_set(p1));
    }
}

/// [port, K3] The peers a lookup starts from (`add_iter_closest`): the first `K_VALUE` keys the walk gave, as peers.
pub(crate) open spec fn seeds_of(rem: Seq<kbucket::Key<PeerId>>) -> Seq<spec::PeerId> {
    rem.take(if rem.len() < 20 { rem.len() as int } else { 20 }).map_values(|k: kbucket::Key<PeerId>| peer_rank(k.spec_preimage()))
}

/// [port, K3] The queries' configuration: the pool is well formed, and its replication
/// factor is the spec's.
pub(crate) proof fn lemma_query_cfg(pool: QueryPool, meta: Map<spec::QueryId, spec::Query>, c: spec::Config)
    requires query_inv(pool, meta, c),
    ensures pool.wf(), c.replication == pool.spec_config().replication_factor.get() as nat,
{
    reveal(query_inv);
}

/// [port, K7-2] A publication's second phase in the pool does not look up (it has no disjoint paths).
pub(crate) proof fn lemma_put_phase_fixed(pool: QueryPool, meta: Map<spec::QueryId, spec::Query>, c: spec::Config, q: QueryId)
    requires query_inv(pool, meta, c), pool.pool().contains_key(q),
    ensures (pool.pool()[q].spec_info() matches QueryInfo::PutRecord { phase: PutRecordPhase::PutRecord { .. }, .. })
        ==> !pool.pool()[q].looks_up() && !pool.pool()[q].is_disjoint(),
{
    reveal(query_inv);
    pool.lemma_wf_ids();
    pool.lemma_at(q);
    pool.pool()[q].lemma_cands_lookup();
}

/// [port, K3] `put_record`'s publication (`StartQuery(Put, None)`): the record stored with deadline `d0` (`PublishLocal`)
/// is published as `rv`, with its own deadline (the code reads no clock; the time of the action `now` is unknown) or,
/// without one, the configured lifetime `ttl` from the TTL `match`'s reading `now`. The start's guard on the record:
/// the stored record, its deadline perhaps shortened (failure-log #15). Its liveness is not a guard of the start
/// (failure-log #14, evidence/k3-6-f14-f15-raw.txt): it holds with a positive lifetime only.
pub(crate) proof fn lemma_publish_guard(v: snode::Node, rv: spec::Record, d0: Option<nat>, now: nat, ttl: nat)
    requires
        v.store.contains_key(rv.key), v.store[rv.key] == (spec::Record { expires: d0, ..rv }),
        match d0 { Some(t) => rv.expires == Some(t), None => rv.expires == Some(now + ttl)
            || rv.expires is None }, // [fix, KAD-06] without a local TTL, no deadline
    ensures
        snode::query_record_source(v, rv),
        d0 is None && ttl > 0 ==> spec::live(rv.expires, now),
{
}

/// [port, K3] Distinct destinations are as many distinct peers.
pub(crate) proof fn lemma_targets_len(ps: Seq<PeerId>)
    requires ps.no_duplicates(),
    ensures ps.map_values(|p: PeerId| peer_rank(p)).to_set().len() == ps.len(),
{
    let rs = ps.map_values(|p: PeerId| peer_rank(p));
    assert(rs.no_duplicates()) by {
        assert forall|a: int, b: int| 0 <= a < rs.len() && 0 <= b < rs.len() && a != b implies rs[a] != rs[b] by {
            crate::ports::kad::surface::views::axiom_views_injective(crate::ports::kad::shims::libp2p_identity::peer_bytes(ps[a]),
                crate::ports::kad::shims::libp2p_identity::peer_bytes(ps[b]));
            crate::ports::kad::shims::libp2p_identity::axiom_peer_bytes_injective(ps[a], ps[b]);
        }
    }
    rs.unique_seq_to_set();
}

/// [port, K3] A lookup's result is among the closest it found.
pub(crate) proof fn lemma_result_among(cands: Map<spec::PeerId, spec::Cand>, k: nat, key: spec::Key, ps: Set<spec::PeerId>,
    p: spec::PeerId)
    requires crate::protocol::Kademlia::lookup_defs::closest_set(cands, k, key, ps), ps.contains(p),
    ensures crate::protocol::Kademlia::lookup_defs::among_closest(cands, k, key, p),
{
    let succ = crate::protocol::Kademlia::lookup_defs::succeeded(cands);
    assert(crate::protocol::Kademlia::lookup_defs::succeeded_closer(cands, key, p)
        =~= succ.filter(|q: spec::PeerId| spec::dist(key, q) < spec::dist(key, p)));
}

/// [port, K7-2] A finished disjoint node lookup, frozen in its ghost record, reports what the spec's `ReportPaths` does:
/// every path ready, the union of the paths' results.
pub(crate) proof fn lemma_report_paths_ok(q: Query, mq: spec::Query, rs: Seq<spec::PeerId>)
    requires
        q.is_disjoint(), pq_ok(q, mq), query_view(q, mq) == mq, q.spec_info() is GetClosestPeers,
        forall|i: int| 0 <= i < q.npaths() ==> #[trigger] q.path_done(i),
        forall|p: spec::PeerId| #[trigger] rs.to_set().contains(p) <==> exists|i: int| 0 <= i < q.npaths()
            && crate::protocol::Kademlia::lookup_defs::in_closest(#[trigger] q.path_cands(i), q.spec_num_results(), crate::ports::kad::surface::views::key_of_kb(q.spec_target()), p),
    ensures crate::protocol::Kademlia::lookup::result_ok(mq, rs.to_set()),
{
    q.lemma_cands_lookup();
    assert(crate::protocol::Kademlia::lookup_defs::is_disjoint(mq));
    let k = crate::protocol::Kademlia::lookup_defs::find_count(mq);
    let key = crate::protocol::Kademlia::lookup_defs::target_key(mq);
    assert(k == q.spec_num_results() && key == crate::ports::kad::surface::views::key_of_kb(q.spec_target()));
    assert forall|i: int| 0 <= i < mq.paths.len() implies crate::protocol::Kademlia::lookup_defs::ready(#[trigger] mq.paths[i].cands, k, key) by {
        assert(mq.paths[i].cands == q.path_cands(i));
        assert(q.path_done(i));
    }
    assert forall|p: spec::PeerId| #[trigger] rs.to_set().contains(p) <==> exists|i: int| 0 <= i < mq.paths.len()
        && crate::protocol::Kademlia::lookup_defs::in_closest(#[trigger] mq.paths[i].cands, k, key, p) by {
        if rs.to_set().contains(p) {
            let i = choose|i: int| 0 <= i < q.npaths() && crate::protocol::Kademlia::lookup_defs::in_closest(#[trigger] q.path_cands(i), q.spec_num_results(),
                crate::ports::kad::surface::views::key_of_kb(q.spec_target()), p);
            assert(mq.paths[i].cands == q.path_cands(i));
        }
        if exists|i: int| 0 <= i < mq.paths.len() && crate::protocol::Kademlia::lookup_defs::in_closest(#[trigger] mq.paths[i].cands, k, key, p) {
            let i = choose|i: int| 0 <= i < mq.paths.len() && crate::protocol::Kademlia::lookup_defs::in_closest(#[trigger] mq.paths[i].cands, k, key, p);
            assert(mq.paths[i].cands == q.path_cands(i));
        }
    }
}

/// [port, K3] An ordinary publication's targets, the result of its lookup (`q`, frozen in `mq`, its step ended in
/// `mq2`), are among the closest peers the lookup found (D4).
pub(crate) proof fn lemma_put_targets(q: Query, mq: spec::Query, mq2: spec::Query, prem: Seq<PeerId>, c: spec::Config)
    requires
        q.wf(), q.looks_up(), q.peers.result_is(prem.map_values(|p: PeerId| peer_rank(p))), pq_ok(q, mq),
        query_view(q, mq) == mq, mq2 == (spec::Query { step: mq.step + 1, ..mq }),
        crate::ports::kad::surface::views::key_of_kb(q.spec_target()) == crate::protocol::Kademlia::lookup_defs::target_key(mq),
        q.spec_num_results() == c.replication,
    ensures
        forall|p: PeerId| #[trigger] prem.to_set().contains(p) ==> match mq2.kind {
            spec::QueryKind::Put { record, .. } => put_target(mq2, c.replication, record.key, peer_rank(p)),
            _ => true,
        },
{
    let rs = prem.map_values(|p: PeerId| peer_rank(p));
    q.lemma_cands_lookup();
    if q.is_disjoint() { q.lemma_paths_result(rs); } else { q.lemma_peers_result(rs); }
    assert forall|p: PeerId| #[trigger] prem.to_set().contains(p) implies match mq2.kind {
        spec::QueryKind::Put { record, .. } => put_target(mq2, c.replication, record.key, peer_rank(p)),
        _ => true,
    } by {
        let i = choose|i: int| 0 <= i < prem.len() && prem[i] == p;
        assert(rs[i] == peer_rank(p));
        assert(rs.to_set().contains(peer_rank(p)));
        if let spec::QueryKind::Put { record, .. } = mq2.kind {
            if q.is_disjoint() {
                // [port, K7-2] in one path's result (the code publishes to the union of the paths' results)
                let j = choose|j: int| 0 <= j < q.npaths() && crate::protocol::Kademlia::lookup_defs::in_closest(#[trigger] q.path_cands(j), q.spec_num_results(),
                    crate::ports::kad::surface::views::key_of_kb(q.spec_target()), peer_rank(p));
                assert(mq2.paths[j].cands == q.path_cands(j));
            } else {
                lemma_result_among(mq.cands, c.replication, record.key, rs.to_set(), peer_rank(p));
            }
        }
    }
}

/// [port, K7-2] A pool query after a `next` that contacted no peer for it, read with its ghost record: the spec's query
/// moved (`query_moved`: candidates timed out; with disjoint paths, the paths' moves over the unchanged union view).
pub(crate) proof fn lemma_view_moved(pq0: Query, pq1: Query, mq: spec::Query)
    requires pq_ok(pq0, mq), crate::ports::kad::query::stepped(pq0, pq1),
    ensures crate::ports::kad::query_log::query_moved(query_view(pq0, mq), query_view(pq1, mq)),
{
    let v0 = query_view(pq0, mq);
    let v1 = query_view(pq1, mq);
    pq0.lemma_cands_lookup();
    pq1.lemma_cands_lookup();
    if !pq0.looks_up() {
        // a publication: nothing the spec sees changes (its record may keep its lookup's paths)
        assert(v1 == v0);
        crate::ports::kad::query_log::lemma_query_moved_refl(v0);
    } else if pq0.is_disjoint() {
        assert(crate::protocol::Kademlia::lookup_defs::is_disjoint(v0));
        assert forall|i: int| 0 <= i < v0.paths.len() implies #[trigger] crate::ports::kad::query_log::path_moved(v0.cands, v0.paths[i], v1.paths[i]) by {
            pq1.lemma_contact_path(None, i);
            assert(crate::ports::kad::query::path_after(pq0, pq1, i, pq1.contact_path(None, i)));
        }
        assert(v1 == (spec::Query { paths: v1.paths, ..v0 }));
    } else {
        assert(!crate::protocol::Kademlia::lookup_defs::is_disjoint(v0));
    }
}

/// [port, K3] The pool after `QueryPool::poll` advanced every query (`Waiting(None)`, `Idle`): the invariant holds and
/// the spec's queries differ by timed-out candidates only.
pub(crate) proof fn lemma_pool_advanced(p0: QueryPool, p1: QueryPool, meta: Map<spec::QueryId, spec::Query>, c: spec::Config)
    requires
        query_inv(p0, meta, c),
        p1.wf(), p1.spec_config() == p0.spec_config(), p1.spec_next_id() == p0.spec_next_id(),
        p1.pool().dom() == p0.pool().dom(),
        forall|id: QueryId| #[trigger] p0.pool().contains_key(id) ==> crate::ports::kad::query::advanced(p0.pool()[id], p1.pool()[id]),
    ensures
        query_inv(p1, meta, c),
        crate::ports::kad::query_log::queries_timed_out(queries_view(p0, meta), queries_view(p1, meta)),
{
    reveal(query_inv);
    p0.lemma_wf_ids();
    p1.lemma_wf_ids();
    assert forall|m: spec::QueryId| #[trigger] p1.at(m) == (match p0.at(m) { Some(pq) => Some(p1.pool()[pq.spec_id()]), None => None })
        && (p0.at(m) matches Some(pq) ==> p0.pool().contains_key(pq.spec_id()) && pq == p0.pool()[pq.spec_id()]) by {
        if exists|id: QueryId| #[trigger] p0.pool().contains_key(id) && id.idx() == m {
            let id = choose|id: QueryId| #[trigger] p0.pool().contains_key(id) && id.idx() == m;
            p0.lemma_at(id);
            p1.lemma_at(id);
        } else {
            p0.lemma_at_none(m);
            p1.lemma_at_none(m);
        }
    }
    assert forall|m: spec::QueryId| #[trigger] p1.at(m) is Some implies paths_ready(p1.at(m).unwrap()) by { // [port, K7-2]
        let pq0 = p0.at(m).unwrap();
        assert(p0.pool().contains_key(pq0.spec_id()));
        lemma_paths_ready_after(pq0, p1.at(m).unwrap(), None);
    }
    assert(query_inv(p1, meta, c));
    let v0 = queries_view(p0, meta);
    let v1 = queries_view(p1, meta);
    assert(v1.dom() =~= v0.dom());
    assert forall|m: spec::QueryId| #[trigger] v1.contains_key(m) implies crate::ports::kad::query_log::query_moved(v0[m], v1[m]) by {
        if let Some(pq0) = p0.at(m) {
            let pq1 = p1.pool()[pq0.spec_id()];
            assert(p1.at(m) == Some(pq1));
            assert(p0.pool().contains_key(pq0.spec_id()));
            lemma_view_moved(pq0, pq1, meta[m]);
        } else {
            crate::ports::kad::query_log::lemma_query_moved_refl(v0[m]);
        }
    }
}

/// [port, K3] The pool after `QueryPool::poll` removed query `q` (`Finished`, `Timeout`) and advanced the others: with
/// `q`'s view frozen in its ghost record, the invariant holds, the spec's queries differ by timed-out candidates
/// only, and `q` reads as its ghost record.
pub(crate) proof fn lemma_pool_removed(p0: QueryPool, p1: QueryPool, q: Query, meta: Map<spec::QueryId, spec::Query>,
    c: spec::Config)
    requires
        query_inv(p0, meta, c),
        p1.wf(), p1.spec_config() == p0.spec_config(), p1.spec_next_id() == p0.spec_next_id(),
        p0.pool().contains_key(q.spec_id()), p1.pool().dom() == p0.pool().dom().remove(q.spec_id()),
        forall|id: QueryId| #[trigger] p1.pool().contains_key(id) ==> crate::ports::kad::query::advanced(p0.pool()[id], p1.pool()[id]),
        crate::ports::kad::query::stepped(p0.pool()[q.spec_id()], q),
        q.spec_finished() || crate::ports::kad::query::advanced(p0.pool()[q.spec_id()], q),
    ensures ({
        let m = q.spec_id().idx();
        let meta2 = meta.insert(m, query_view(q, meta[m]));
        &&& query_inv(p1, meta2, c)
        &&& crate::ports::kad::query_log::queries_timed_out(queries_view(p0, meta), queries_view(p1, meta2))
        &&& p1.at(m) is None && meta.contains_key(m) && pq_ok(q, meta2[m]) && query_view(q, meta2[m]) == meta2[m]
        &&& (q.looks_up() && !(q.spec_info() is GetClosestPeers) ==> q.spec_num_results() == c.replication)
        &&& (q.spec_info() is GetClosestPeers ==> !p0.pool()[q.spec_id()].spec_finished())
    }),
{
    reveal(query_inv);
    let rid = q.spec_id();
    let m = rid.idx();
    let meta2 = meta.insert(m, query_view(q, meta[m]));
    p0.lemma_wf_ids();
    p1.lemma_wf_ids();
    p0.lemma_at(rid);
    p1.lemma_at(rid);
    assert forall|m2: spec::QueryId| m2 != m implies #[trigger] p1.at(m2) == (match p0.at(m2) { Some(pq) => Some(p1.pool()[pq.spec_id()]), None => None })
        && (p0.at(m2) matches Some(pq) ==> p0.pool().contains_key(pq.spec_id()) && pq == p0.pool()[pq.spec_id()] && pq.spec_id() != rid) by {
        if exists|id: QueryId| #[trigger] p0.pool().contains_key(id) && id.idx() == m2 {
            let id = choose|id: QueryId| #[trigger] p0.pool().contains_key(id) && id.idx() == m2;
            p0.lemma_at(id);
            p1.lemma_at(id);
        } else {
            p0.lemma_at_none(m2);
            assert forall|id: QueryId| #[trigger] p1.pool().contains_key(id) implies id.idx() != m2 by {}
            p1.lemma_at_none(m2);
        }
    }
    assert(p1.at(m) is None);
    { // [port, K7-2] the removed query read with its frozen record
        let pq0 = p0.pool()[rid];
        lemma_paths_ready_after(pq0, q, None);
        let mv = query_view(q, meta[m]);
        assert(query_view(q, mv).paths =~= mv.paths);
        assert(query_view(q, mv) == mv);
    }
    assert forall|m2: spec::QueryId| #[trigger] p1.at(m2) is Some implies paths_ready(p1.at(m2).unwrap()) by { // [port, K7-2]
        let pq0 = p0.at(m2).unwrap();
        assert(p0.pool().contains_key(pq0.spec_id()));
        lemma_paths_ready_after(pq0, p1.at(m2).unwrap(), None);
    }
    assert(query_inv(p1, meta2, c));
    let v0 = queries_view(p0, meta);
    let v1 = queries_view(p1, meta2);
    assert(v1.dom() =~= v0.dom());
    assert forall|m2: spec::QueryId| #[trigger] v1.contains_key(m2) implies crate::ports::kad::query_log::query_moved(v0[m2], v1[m2]) by {
        if m2 == m {
            lemma_view_moved(p0.pool()[rid], q, meta[m]);
        } else if let Some(pq0) = p0.at(m2) {
            assert(p1.at(m2) == Some(p1.pool()[pq0.spec_id()]));
            assert(p0.pool().contains_key(pq0.spec_id()));
            lemma_view_moved(pq0, p1.pool()[pq0.spec_id()], meta[m2]);
        } else {
            crate::ports::kad::query_log::lemma_query_moved_refl(v0[m2]);
        }
    }
}

/// [port, K3] The spec's queries just before `SendRequest` contacts `peer` for query `m`: the pool's view, with the
/// contacted lookup candidate not contacted yet.
pub(crate) open spec fn before_contact(v1: Map<spec::QueryId, spec::Query>, m: spec::QueryId, peer: spec::PeerId, lookup: bool)
    -> Map<spec::QueryId, spec::Query>
{
    if lookup {
        let qr = v1[m];
        v1.insert(m, spec::Query { cands: qr.cands.insert(peer, spec::Cand::NotContacted),
            // [port, K7-2] with disjoint paths, the contacting path has not contacted the peer, which has no owner
            paths: if crate::protocol::Kademlia::lookup_defs::is_disjoint(qr) { qr.paths.update(qr.owner[peer] as int, spec::Path {
                cands: qr.paths[qr.owner[peer] as int].cands.insert(peer, spec::Cand::NotContacted), ..qr.paths[qr.owner[peer] as int] }) }
                else { qr.paths },
            owner: if crate::protocol::Kademlia::lookup_defs::is_disjoint(qr) { qr.owner.remove(peer) } else { qr.owner },
            ..qr })
    } else { v1 }
}

/// [port, K7-2] A lookup after its request to `peer` went out: the candidate waited for (`SendRequest`); with disjoint
/// paths, by the union view and by path `k`, which owns the peer (`SendPathRequest`).
pub(crate) open spec fn sent_view(qr: spec::Query, peer: spec::PeerId, k: nat) -> spec::Query {
    if crate::protocol::Kademlia::lookup_defs::is_disjoint(qr) {
        spec::Query { cands: qr.cands.insert(peer, spec::Cand::Waiting),
            paths: qr.paths.update(k as int, spec::Path { cands: qr.paths[k as int].cands.insert(peer, spec::Cand::Waiting), ..qr.paths[k as int] }),
            owner: qr.owner.insert(peer, k), ..qr }
    } else { crate::protocol::Kademlia::lookup_defs::contact(qr, peer) }
}

/// [port, K7-2] `SendPathRequest`'s guard on the query, the path and the peer (but its activity and lookup kind).
pub(crate) open spec fn path_send_ok(qr: spec::Query, k: nat, peer: spec::PeerId) -> bool {
    &&& k < qr.paths.len() && !qr.paths[k as int].done
    &&& qr.paths[k as int].cands.contains_key(peer) && qr.paths[k as int].cands[peer] == spec::Cand::NotContacted
    &&& qr.cands.contains_key(peer) && qr.cands[peer] == spec::Cand::NotContacted
}

/// [port, K3] The pool after `QueryPool::poll` handed out query `qid` (now `p1`'s, reading as `qv`) to contact `peer` and
/// advanced the others: the invariant holds; before the contact, the spec's queries moved (`queries_timed_out`); the
/// contact gives the pool's view ([K7-2] with disjoint paths, by the path `k` that owns the peer, `SendPathRequest`).
pub(crate) proof fn lemma_pool_contacted(p0: QueryPool, p1: QueryPool, qid: QueryId, qv: Query, peer: PeerId,
    meta: Map<spec::QueryId, spec::Query>, c: spec::Config)
    requires
        query_inv(p0, meta, c),
        p1.wf(), p1.spec_config() == p0.spec_config(), p1.spec_next_id() == p0.spec_next_id(),
        p1.pool().dom() == p0.pool().dom(), p0.pool().contains_key(qid),
        forall|id: QueryId| #[trigger] p0.pool().contains_key(id) && id != qid
            ==> crate::ports::kad::query::advanced(p0.pool()[id], p1.pool()[id]),
        crate::ports::kad::query::contacted(p0.pool()[qid], qv, peer),
        p1.pool()[qid].wf(), p1.pool()[qid].keeps(&qv), p1.pool()[qid].cands() == qv.cands(),
        p1.pool()[qid].same_paths(&qv), // [port, K7-2]
        p1.pool()[qid].spec_finished() == qv.spec_finished()
            || (qv.spec_info() matches QueryInfo::AddProvider { phase: AddProviderPhase::AddProvider { .. }, .. }),
    ensures ({
        let m = qid.idx();
        let rank = peer_rank(peer);
        let k = qv.owner()[rank];
        let v1 = queries_view(p1, meta);
        let q2 = before_contact(v1, m, rank, qv.looks_up());
        &&& query_inv(p1, meta, c)
        &&& crate::ports::kad::query_log::queries_timed_out(queries_view(p0, meta), q2)
        &&& meta.contains_key(m) && p1.at(m) == Some(p1.pool()[qid]) && pq_ok(qv, meta[m])
        &&& qv.looks_up() ==> q2[m].cands.contains_key(rank) && q2[m].cands[rank] == spec::Cand::NotContacted
            && v1 == q2.insert(m, sent_view(q2[m], rank, k))
        &&& qv.looks_up() ==> crate::protocol::Kademlia::lookup_defs::is_disjoint(q2[m]) == qv.is_disjoint() // [port, K7-2]
        &&& qv.is_disjoint() ==> path_send_ok(q2[m], k, rank)
        &&& !qv.looks_up() ==> v1 == q2
        &&& q2.contains_key(m) && q2[m].kind == meta[m].kind && q2[m].step == meta[m].step && q2[m].active == meta[m].active
        &&& publishes_among_closest(p0.pool()[qid], meta[m], c) && q2[m].cands == meta[m].cands && q2[m].paths == meta[m].paths
                || qv.looks_up()
    }),
{
    reveal(query_inv);
    p0.lemma_wf_ids();
    p1.lemma_wf_ids();
    let m = qid.idx();
    let rank = peer_rank(peer);
    p0.lemma_at(qid);
    p1.lemma_at(qid);
    assert forall|m2: spec::QueryId| #[trigger] p1.at(m2) == (match p0.at(m2) { Some(pq) => Some(p1.pool()[pq.spec_id()]), None => None })
        && (p0.at(m2) matches Some(pq) ==> p0.pool().contains_key(pq.spec_id()) && pq == p0.pool()[pq.spec_id()]) by {
        if exists|id: QueryId| #[trigger] p0.pool().contains_key(id) && id.idx() == m2 {
            let id = choose|id: QueryId| #[trigger] p0.pool().contains_key(id) && id.idx() == m2;
            p0.lemma_at(id);
            p1.lemma_at(id);
        } else {
            p0.lemma_at_none(m2);
            p1.lemma_at_none(m2);
        }
    }
    assert forall|m2: spec::QueryId| #[trigger] p1.at(m2) is Some implies paths_ready(p1.at(m2).unwrap()) by { // [port, K7-2]
        let pq0 = p0.at(m2).unwrap();
        assert(p0.pool().contains_key(pq0.spec_id()));
        if pq0.spec_id() == qid {
            lemma_paths_ready_after(pq0, qv, Some(peer));
            lemma_paths_ready_frame(qv, p1.pool()[qid]);
        } else {
            lemma_paths_ready_after(pq0, p1.at(m2).unwrap(), None);
        }
    }
    assert(query_inv(p1, meta, c));
    let v0 = queries_view(p0, meta);
    let v1 = queries_view(p1, meta);
    let q2 = before_contact(v1, m, rank, qv.looks_up());
    assert(q2.dom() =~= v0.dom());
    let pq0 = p0.pool()[qid];
    let pq1 = p1.pool()[qid];
    let mq = meta[m];
    assert(p0.at(m) == Some(pq0) && p1.at(m) == Some(pq1));
    assert(v0[m] == query_view(pq0, mq) && v1[m] == query_view(pq1, mq));
    assert(pq1.spec_info() == pq0.spec_info() && pq1.looks_up() == pq0.looks_up() && qv.looks_up() == pq0.looks_up());
    assert(pq_ok(pq0, mq));
    pq0.lemma_cands_lookup();
    qv.lemma_cands_lookup();
    pq1.lemma_cands_lookup();
    let k = qv.owner()[rank];
    lemma_paths_ready_after(pq0, qv, Some(peer)); // [port, K7-2]
    assert(pq_ok(qv, mq));
    // the contacted query, before and after the contact
    if qv.is_disjoint() {
        assert(crate::protocol::Kademlia::lookup_defs::is_disjoint(v0[m]) && crate::protocol::Kademlia::lookup_defs::is_disjoint(v1[m]));
        assert(pq1.path_cands(k as int) == qv.path_cands(k as int));
        assert(qv.path_cands(k as int)[rank] == spec::Cand::Waiting);
        qv.lemma_contact_path(Some(peer), k as int);
        assert(crate::ports::kad::query::path_after(pq0, qv, k as int, qv.contact_path(Some(peer), k as int)));
        assert(qv.path_cands(k as int).contains_key(rank));
        assert(v1[m].paths[k as int].cands == qv.path_cands(k as int));
        assert(q2[m].paths[k as int].cands == qv.path_cands(k as int).insert(rank, spec::Cand::NotContacted));
        assert(q2[m].cands =~= v0[m].cands) by {
            assert(qv.cands() == pq0.cands().insert(rank, spec::Cand::Waiting));
        }
        assert(q2[m].owner =~= v0[m].owner) by {
            assert(qv.owner() == pq0.owner().insert(rank, k));
        }
        assert forall|i: int| 0 <= i < v0[m].paths.len() implies #[trigger] crate::ports::kad::query_log::path_moved(v0[m].cands, v0[m].paths[i], q2[m].paths[i]) by {
            qv.lemma_contact_path(Some(peer), i);
            assert(crate::ports::kad::query::path_after(pq0, qv, i, qv.contact_path(Some(peer), i)));
            assert(pq1.path_cands(i) == qv.path_cands(i) && pq1.path_done(i) == qv.path_done(i));
            if i == k as int {
                let oc = pq0.path_cands(i);
                let nc = q2[m].paths[i].cands;
                assert(nc.dom() =~= oc.dom());
                assert forall|y: spec::PeerId| #[trigger] nc.contains_key(y) implies crate::ports::kad::query_log::step_cand(oc[y], nc[y],
                    crate::ports::kad::query_log::ucontacted(pq0.cands(), y), pq0.cands()[y], None::<spec::PeerId> == Some(y)) by {
                    if y != rank {
                        assert(crate::ports::kad::query_log::step_cand(oc[y], qv.path_cands(i)[y], crate::ports::kad::query_log::ucontacted(pq0.cands(), y), pq0.cands()[y],
                            Some(rank) == Some(y)));
                    }
                }
                assert(!pq0.path_done(i));
            }
        }
        assert(q2[m] == (spec::Query { paths: q2[m].paths, ..v0[m] }));
        assert(crate::ports::kad::query_log::query_moved(v0[m], q2[m]));
        assert(v1[m] == sent_view(q2[m], rank, k)) by {
            assert(v1[m].cands =~= q2[m].cands.insert(rank, spec::Cand::Waiting));
            assert(v1[m].owner =~= q2[m].owner.insert(rank, k));
            assert(v1[m].paths[k as int].cands =~= q2[m].paths[k as int].cands.insert(rank, spec::Cand::Waiting));
            assert(v1[m].paths =~= q2[m].paths.update(k as int, spec::Path {
                cands: q2[m].paths[k as int].cands.insert(rank, spec::Cand::Waiting), ..q2[m].paths[k as int] }));
        }
    } else if qv.looks_up() {
        assert(!crate::protocol::Kademlia::lookup_defs::is_disjoint(v0[m]) && !crate::protocol::Kademlia::lookup_defs::is_disjoint(v1[m]));
        assert(q2[m].cands.dom() =~= v0[m].cands.dom());
        assert forall|x: spec::PeerId| #[trigger] q2[m].cands.contains_key(x) implies q2[m].cands[x] == v0[m].cands[x]
            || (v0[m].cands[x] == spec::Cand::Waiting && q2[m].cands[x] == spec::Cand::Unresponsive) by {
            if x == rank { assert(q2[m].cands[x] == spec::Cand::NotContacted); }
            else { assert(q2[m].cands[x] == pq1.cands()[x]); }
        }
        assert(q2[m] == (spec::Query { cands: q2[m].cands, ..v0[m] }));
        assert(v0[m].active);
        assert(crate::ports::kad::query_log::query_moved(v0[m], q2[m]));
        assert(v1[m] == sent_view(q2[m], rank, k)) by {
            assert(v1[m].cands =~= q2[m].cands.insert(rank, spec::Cand::Waiting));
        }
    } else {
        assert(q2[m] == v0[m]);
        crate::ports::kad::query_log::lemma_query_moved_refl(v0[m]);
    }
    assert forall|m2: spec::QueryId| #[trigger] q2.contains_key(m2) implies crate::ports::kad::query_log::query_moved(v0[m2], q2[m2]) by {
        if m2 == m {
        } else if let Some(pqa) = p0.at(m2) {
            p0.lemma_at_idx(m2);
            assert(pqa.spec_id().idx() == m2);
            assert(pqa.spec_id() != qid);
            assert(q2[m2] == v1[m2]);
            lemma_view_moved(pqa, p1.pool()[pqa.spec_id()], meta[m2]);
        } else {
            assert(q2[m2] == v1[m2]);
            crate::ports::kad::query_log::lemma_query_moved_refl(v0[m2]);
        }
    }
    if qv.looks_up() {
        assert(v1 =~= q2.insert(m, sent_view(q2[m], rank, k)));
    }
    assert(qv.looks_up() ==> crate::protocol::Kademlia::lookup_defs::is_disjoint(q2[m]) == qv.is_disjoint());
    assert(qv.is_disjoint() ==> path_send_ok(q2[m], k, rank));
    assert(query_inv(p1, meta, c));
    assert(crate::ports::kad::query_log::queries_timed_out(queries_view(p0, meta), q2));
}

/// [port, K3] The request the behaviour hands out for query `m` to `peer` is one the spec allows (`SendRequest`), and says
/// on the wire what the spec sends.
pub(crate) proof fn lemma_request_ok(c: spec::Config, t: nat, s1: snode::Node, m: spec::QueryId, peer: PeerId, qv: Query,
    mq: spec::Query, qid: QueryId, ev: HandlerIn, t_enc: nat, ttl: Option<nat>, pq0: Query)
    requires
        s1.queries.contains_key(m), s1.queries[m].kind == mq.kind, s1.queries[m].active == mq.active,
        s1.queries[m].step == mq.step,
        pq_ok(qv, mq), request_of(qv.spec_info(), qid, ev), qid.idx() == m,
        !(qv.spec_info() matches QueryInfo::AddProvider { phase: AddProviderPhase::AddProvider { .. }, .. }),
        qv.looks_up() ==> s1.queries[m].cands.contains_key(peer_rank(peer))
            && s1.queries[m].cands[peer_rank(peer)] == spec::Cand::NotContacted,
        !qv.looks_up() ==> qv.members().contains(peer) && s1.queries[m].cands == mq.cands && s1.queries[m].paths == mq.paths
            && pq0.members() == qv.members() && publishes_among_closest(pq0, mq, c) && !pq0.looks_up(),
        ttl == (if qv.looks_up() { None } else { match qv.spec_info() {
            QueryInfo::PutRecord { record, .. } => crate::ports::kad::surface::transport::proto_ttl(record.expires, t_enc), _ => None } }),
        t <= t_enc, c.granularity == crate::ports::kad::surface::views::ticks_per_sec(),
    ensures ({
        let (origin, hops) = match mq.kind { spec::QueryKind::Put { record, .. } =>
            if spec::live(record.expires, t) { (record.origin, record.hops) } else { (Some(t), 0nat) }, _ => (None, 0nat) };
        &&& (!qv.looks_up() || s1.queries[m].paths.len() == 0) ==> snode::send_request_ok(c, t, s1, m, peer_rank(peer), ttl) // [port, K7-2] without paths
        &&& crate::ports::kad::surface::transport::request_body(ev, t_enc, origin, hops) == Some(snode::request_for(s1, m, peer_rank(peer), ttl, c, t).1)
    }),
{
    let rank = peer_rank(peer);
    if !qv.looks_up() {
        if let spec::QueryKind::Put { record, targets } = mq.kind {
            if let QueryInfo::PutRecord { record: cr, .. } = qv.spec_info() {
                crate::ports::kad::surface::transport::lemma_proto_ttl_le(cr.expires, t, t_enc);
                crate::ports::kad::surface::transport::lemma_encoded_with_lifetime(cr.expires, t_enc); // [fix, KAD-05]
            }
            assert(match targets { Some(tg) => tg.contains(rank), None => put_target(s1.queries[m], c.replication, record.key, rank) }); // the peer is a target
            assert(snode::publishes(c, record, ttl, t)); // a faithful encoding (a record past its deadline: failure-log #22)
        }
    }
}

/// [port, K3] The announcement the behaviour hands out for a provider publication is one the spec allows
/// (`SendAddProvider`), and says on the wire what the spec sends.
pub(crate) proof fn lemma_announce_ok(s1: snode::Node, kv: spec::Key, qv: Query, mq: spec::Query, qid: QueryId, ev: HandlerIn,
    t_enc: nat, me: PeerId)
    requires
        pq_ok(qv, mq), request_of(qv.spec_info(), qid, ev),
        qv.spec_info() matches QueryInfo::AddProvider { phase: AddProviderPhase::AddProvider { provider_id, .. }, .. },
        match qv.spec_info() { QueryInfo::AddProvider { phase: AddProviderPhase::AddProvider { provider_id, .. }, key, .. } =>
            provider_id == me && kv == crate::ports::kad::surface::views::key_view(key), _ => true },
        s1.id == peer_rank(me),
        s1.provided.contains_key(kv), // KG26: the node still provides the key (failure-log #24)
    ensures
        crate::ports::kad::surface::transport::request_body(ev, t_enc, None, 0) == Some(spec::Body::AddProvider { key: kv, provider: s1.id,
            addrs: crate::ports::kad::surface::transport::announced_addrs(ev) }),
{
    if let HandlerIn::AddProvider { key: k, provider: p, .. } = ev {
        assert(crate::ports::kad::surface::views::key_view(k) == kv); // the key
        assert(peer_rank(p.node_id) == s1.id); // the provider is the node
    }
}

/// [port, K3] The send `poll` logs after the timeouts (the log `l1`): `SendRequest` ([K7-2] `SendPathRequest` from path `k`
/// for a lookup with disjoint paths), or `SendAddProvider` for a provider publication's announcement; the log, the
/// pending and issued requests and the next request number it leaves.
pub(crate) proof fn lemma_send_step(c: spec::Config, id: spec::PeerId, l1: Seq<gl::Entry>, t: nat, m: spec::QueryId, peer: PeerId,
    qv: Query, mq: spec::Query, qid: QueryId, ev: HandlerIn, now: Instant, pq0: Query, me: PeerId, k: nat)
    -> (r: (Seq<gl::Entry>, Map<nat, spec::Request>, Map<nat, spec::Request>, nat))
    requires
        gl::log_inv(c, id, l1), gl::fully_closed(l1),
        t == crate::ports::kad::surface::views::time_of(now), c.granularity == crate::ports::kad::surface::views::ticks_per_sec(),
        id == peer_rank(me), qid.idx() == m, gl::replay(id, l1).id == id,
        gl::replay(id, l1).queries.contains_key(m), gl::replay(id, l1).queries[m].kind == mq.kind,
        gl::replay(id, l1).queries[m].active == mq.active, gl::replay(id, l1).queries[m].step == mq.step,
        qv.looks_up() ==> crate::protocol::Kademlia::lookup_defs::is_disjoint(gl::replay(id, l1).queries[m]) == qv.is_disjoint(), // [port, K7-2]
        qv.is_disjoint() ==> path_send_ok(gl::replay(id, l1).queries[m], k, peer_rank(peer)),
        pq_ok(qv, mq), request_of(qv.spec_info(), qid, ev),
        qv.looks_up() ==> gl::replay(id, l1).queries[m].cands.contains_key(peer_rank(peer))
            && gl::replay(id, l1).queries[m].cands[peer_rank(peer)] == spec::Cand::NotContacted,
        !qv.looks_up() ==> qv.members().contains(peer) && gl::replay(id, l1).queries[m].cands == mq.cands
            && gl::replay(id, l1).queries[m].paths == mq.paths
            && pq0.members() == qv.members() && publishes_among_closest(pq0, mq, c) && !pq0.looks_up(),
        match qv.spec_info() { QueryInfo::AddProvider { phase: AddProviderPhase::AddProvider { provider_id, .. }, .. } => provider_id == me,
            _ => true },
        // [fix, KAD-15] an announcement: the node provides the key (checked when it is sent)
        match qv.spec_info() { QueryInfo::AddProvider { key, phase: AddProviderPhase::AddProvider { .. }, .. } =>
            gl::replay(id, l1).provided.contains_key(crate::ports::kad::surface::views::key_view(key)), _ => true },
    ensures ({
        let s1 = gl::replay(id, l1);
        &&& gl::log_inv(c, id, r.0) && gl::fully_closed(r.0) && gl::log_grows(l1, r.0)
        &&& crate::ports::kad::surface::inputs::quiet(l1, r.0) // [IOMatch-in]
        &&& gl::replay(id, r.0) == (snode::Node {
                queries: if qv.looks_up() { s1.queries.insert(m, sent_view(s1.queries[m], peer_rank(peer), k)) }
                    else { s1.queries },
                pending: r.1, issued: r.2, next_seq: r.3, ..s1 })
        // [port, K3-5] the request it issues, if any: to `peer`, for `m`; a PUT_VALUE request only for a publication
        &&& sent_one(s1.pending, s1.issued, s1.next_seq, r.1, r.2, peer_rank(peer), m, qv.looks_up())
        // [outputs] the request handed to the handler is the segment's `Send`
        &&& crate::ports::kad::surface::transport::sent_ok(id, r.0, peer, ev)
        // [A24, KIO] and it is this step's own `Send`: the packet the send record takes
        &&& crate::ports::kad::surface::io::sent_new(id, l1, r.0, peer, ev)
    }),
{
    broadcast use crate::ports::kad::surface::inputs::group_quiet; // [IOMatch-in] what follows logs no packet consumed
    let s1 = gl::replay(id, l1);
    let rank = peer_rank(peer);
    qv.lemma_cands_lookup();
    crate::ports::kad::surface::transport::axiom_encoded_after(s1.next_seq, now);
    let t_enc = crate::ports::kad::surface::transport::encoded_at(s1.next_seq);
    if qv.spec_info() matches QueryInfo::AddProvider { phase: AddProviderPhase::AddProvider { .. }, .. } {
        let kv = match qv.spec_info() { QueryInfo::AddProvider { key, .. } => crate::ports::kad::surface::views::key_view(key), _ => arbitrary() };
        lemma_announce_ok(s1, kv, qv, mq, qid, ev, t_enc, me);
        let addrs = crate::ports::kad::surface::transport::announced_addrs(ev);
        crate::ports::kad::query_log::lemma_send_add_provider_log(c, id, l1, rank, kv, addrs, t);
        assert(!qv.looks_up());
        // [outputs] the announcement is the segment's one send, and says what the handler was given
        let body = spec::Body::AddProvider { key: kv, provider: s1.id, addrs };
        let pkt = snode::request(s1, rank, body, t);
        gl::lemma_full_seg_recorded(l1, t, None, seq![gl::Field::NextSeq(s1.next_seq + 1)], seq![pkt], snode::Step::SendAddProvider { peer: rank, key: kv, addrs });
        assert(crate::ports::kad::surface::transport::request_body(ev, t_enc, None, 0) == Some(body));
        crate::ports::kad::surface::transport::lemma_sent_ok_of_recorded(id, crate::ports::kad::query_log::send_add_provider_log(id, l1, rank, kv, addrs, t), pkt, peer, ev);
        crate::ports::kad::surface::io::lemma_full_seg_new_send(l1, t, None, seq![gl::Field::NextSeq(s1.next_seq + 1)], seq![pkt], snode::Step::SendAddProvider { peer: rank, key: kv, addrs }, 0);
        crate::ports::kad::surface::io::lemma_sent_new_of(id, l1, crate::ports::kad::query_log::send_add_provider_log(id, l1, rank, kv, addrs, t), peer, ev, pkt); // [A24, KIO]
        (crate::ports::kad::query_log::send_add_provider_log(id, l1, rank, kv, addrs, t), s1.pending, s1.issued, s1.next_seq + 1)
    } else if qv.is_disjoint() {
        // [port, K7-2] a lookup with disjoint paths: path `k` contacts the peer (`SendPathRequest`); the request is a
        // lookup's (`request_for`, no lifetime)
        lemma_request_ok(c, t, s1, m, peer, qv, mq, qid, ev, t_enc, None, pq0);
        assert(crate::protocol::Kademlia::lookup_defs::is_lookup(s1.queries[m]) == qv.looks_up());
        crate::ports::kad::query_log::lemma_send_path_request_log(c, id, l1, m, k, rank, t);
        let s2 = crate::ports::kad::query_log::after_path_send(c, s1, m, k, rank, t);
        assert(s2.queries == s1.queries.insert(m, sent_view(s1.queries[m], rank, k)));
        // [outputs] the request is the segment's one send, and says what the handler was given
        let body = snode::request_for(s1, m, rank, None, c, t).1;
        let pkt = snode::request(s1, rank, body, t);
        let (origin, hops) = match mq.kind { spec::QueryKind::Put { record, .. } =>
            if spec::live(record.expires, t) { (record.origin, record.hops) } else { (Some(t), 0nat) }, _ => (None, 0nat) };
        gl::lemma_full_seg_recorded(l1, t, None, seq![gl::Field::Pending(s2.pending), gl::Field::Issued(s2.issued),
            gl::Field::NextSeq(s2.next_seq), gl::Field::Queries(s2.queries)], seq![pkt], snode::Step::SendPathRequest { query: m, path: k, peer: rank });
        assert(crate::ports::kad::surface::transport::request_body(ev, t_enc, origin, hops) == Some(body));
        crate::ports::kad::surface::transport::lemma_sent_ok_of_recorded(id, crate::ports::kad::query_log::send_path_request_log(c, id, l1, m, k, rank, t), pkt, peer, ev);
        crate::ports::kad::surface::io::lemma_full_seg_new_send(l1, t, None, seq![gl::Field::Pending(s2.pending), gl::Field::Issued(s2.issued),
            gl::Field::NextSeq(s2.next_seq), gl::Field::Queries(s2.queries)], seq![pkt], snode::Step::SendPathRequest { query: m, path: k, peer: rank }, 0);
        crate::ports::kad::surface::io::lemma_sent_new_of(id, l1, crate::ports::kad::query_log::send_path_request_log(c, id, l1, m, k, rank, t), peer, ev, pkt); // [A24, KIO]
        (crate::ports::kad::query_log::send_path_request_log(c, id, l1, m, k, rank, t), s2.pending, s2.issued, s2.next_seq)
    } else {
        let ttl: Option<nat> = if qv.looks_up() { None } else {
            match qv.spec_info() { QueryInfo::PutRecord { record, .. } => crate::ports::kad::surface::transport::proto_ttl(record.expires, t_enc), _ => None } };
        lemma_request_ok(c, t, s1, m, peer, qv, mq, qid, ev, t_enc, ttl, pq0);
        crate::ports::kad::query_log::lemma_send_request_log(c, id, l1, m, rank, ttl, t);
        let s2 = crate::ports::kad::query_log::after_send(c, s1, m, rank, ttl, t);
        assert(crate::protocol::Kademlia::lookup_defs::is_lookup(s1.queries[m]) == qv.looks_up());
        // [outputs] the request is the segment's one send, and says what the handler was given
        let body = snode::request_for(s1, m, rank, ttl, c, t).1;
        let pkt = snode::request(s1, rank, body, t);
        let (origin, hops) = match mq.kind { spec::QueryKind::Put { record, .. } =>
            if spec::live(record.expires, t) { (record.origin, record.hops) } else { (Some(t), 0nat) }, _ => (None, 0nat) };
        gl::lemma_full_seg_recorded(l1, t, None, seq![gl::Field::Pending(s2.pending), gl::Field::Issued(s2.issued),
            gl::Field::NextSeq(s2.next_seq), gl::Field::Queries(s2.queries)], seq![pkt], snode::Step::SendRequest { query: m, peer: rank, ttl });
        assert(crate::ports::kad::surface::transport::request_body(ev, t_enc, origin, hops) == Some(body));
        crate::ports::kad::surface::transport::lemma_sent_ok_of_recorded(id, crate::ports::kad::query_log::send_request_log(c, id, l1, m, rank, ttl, t), pkt, peer, ev);
        crate::ports::kad::surface::io::lemma_full_seg_new_send(l1, t, None, seq![gl::Field::Pending(s2.pending), gl::Field::Issued(s2.issued),
            gl::Field::NextSeq(s2.next_seq), gl::Field::Queries(s2.queries)], seq![pkt], snode::Step::SendRequest { query: m, peer: rank, ttl }, 0);
        crate::ports::kad::surface::io::lemma_sent_new_of(id, l1, crate::ports::kad::query_log::send_request_log(c, id, l1, m, rank, ttl, t), peer, ev, pkt); // [A24, KIO]
        (crate::ports::kad::query_log::send_request_log(c, id, l1, m, rank, ttl, t), s2.pending, s2.issued, s2.next_seq)
    }
}

/// [port, K3-5] The pending and issued requests after a send: unchanged, or one new request numbered `ns` to `peer` for
/// `m`, a PUT_VALUE request only when the query does not look up.
pub(crate) open spec fn sent_one(pend0: Map<nat, spec::Request>, iss0: Map<nat, spec::Request>, ns: nat,
    pend1: Map<nat, spec::Request>, iss1: Map<nat, spec::Request>, peer: spec::PeerId, m: nat, looks_up: bool) -> bool
{
    (!looks_up && pend1 == pend0 && iss1 == iss0) // [port, K3-4b] a lookup's contact always issues its request
    || (iss1 == iss0.insert(ns, iss1[ns]) && pend1 == pend0.insert(ns, iss1[ns]) && iss1[ns].peer == peer
        && iss1[ns].query == m && (iss1[ns].kind is Put ==> !looks_up))
}

/// [port, K3-4b] `waits_ok` after `QueryPool::poll` handed out query `qid` to contact `peer` and the behaviour logged the
/// request (`sent_one`): a lookup now waits for `peer`, with the new request pending; the other queries advanced.
pub(crate) proof fn lemma_waits_sent(p0: QueryPool, p1: QueryPool, qid: QueryId, qv: Query, peer: PeerId,
    pend0: Map<nat, spec::Request>, iss0: Map<nat, spec::Request>, ns: nat, pend1: Map<nat, spec::Request>,
    iss1: Map<nat, spec::Request>)
    requires
        waits_ok(p0, pend0),
        forall|seq: nat| #[trigger] iss0.contains_key(seq) ==> seq < ns,
        forall|seq: nat| #[trigger] pend0.contains_key(seq) ==> iss0.contains_key(seq),
        p1.pool().dom() == p0.pool().dom(), p0.pool().contains_key(qid),
        forall|id: QueryId| #[trigger] p0.pool().contains_key(id) && id != qid
            ==> crate::ports::kad::query::advanced(p0.pool()[id], p1.pool()[id]),
        crate::ports::kad::query::contacted(p0.pool()[qid], qv, peer),
        p1.pool()[qid].keeps(&qv), p1.pool()[qid].cands() == qv.cands(),
        sent_one(pend0, iss0, ns, pend1, iss1, peer_rank(peer), qid.idx(), qv.looks_up()),
    ensures waits_ok(p1, pend1),
{
    reveal(waits_ok);
    let m = qid.idx();
    let rk = peer_rank(peer);
    let q0 = p0.pool()[qid];
    let q1 = p1.pool()[qid];
    assert(waits_q(q0, m, pend0));
    assert forall|seq: nat| #[trigger] pend0.contains_key(seq) implies pend1.contains_key(seq) && pend1[seq] == pend0[seq] by {
        assert(iss0.contains_key(seq));
    }
    if q1.looks_up() && !q1.spec_finished() {
        assert forall|p: spec::PeerId| #[trigger] q1.cands().contains_key(p)
            && crate::protocol::Kademlia::lookup::awaiting(q1.cands()[p]) implies has_req(pend1, m, p) by {
            if p == rk {
                assert(pend1.contains_key(ns) && pend1[ns].query == m && pend1[ns].peer == p);
            } else {
                assert(q0.cands().contains_key(p));
                let seq = choose|seq: nat| #[trigger] pend0.contains_key(seq) && pend0[seq].query == m
                    && pend0[seq].peer == p && crate::protocol::Kademlia::lookup_defs::lookup_kind(pend0[seq].kind);
                assert(pend1.contains_key(seq));
            }
        }
    }
    assert(waits_q(q1, m, pend1));
    assert forall|q: QueryId| #[trigger] p1.pool().contains_key(q) && q != qid implies p0.pool().contains_key(q)
        && shrinks(p0.pool()[q], p1.pool()[q]) by {
        lemma_shrinks_advanced(p0.pool()[q], p1.pool()[q]);
    }
    lemma_waits(p0, p1, pend0, pend1);
}

/// [port, K3-5] `puts_ok` after `QueryPool::poll` handed out query `qid` to contact `peer` and the behaviour logged the
/// request (`sent_one`): a publication's new PUT_VALUE request goes to the target it has just emitted.
pub(crate) proof fn lemma_puts_sent(p0: QueryPool, p1: QueryPool, qid: QueryId, qv: Query, peer: PeerId,
    pend0: Map<nat, spec::Request>, iss0: Map<nat, spec::Request>, ns: nat, pend1: Map<nat, spec::Request>,
    iss1: Map<nat, spec::Request>, meta: Map<spec::QueryId, spec::Query>, c: spec::Config)
    requires
        puts_ok(p0, pend0, iss0), query_inv(p0, meta, c),
        forall|seq: nat| #[trigger] iss0.contains_key(seq) ==> seq < ns,
        forall|seq: nat| #[trigger] pend0.contains_key(seq) ==> iss0.contains_key(seq),
        p1.pool().dom() == p0.pool().dom(), p0.pool().contains_key(qid),
        forall|id: QueryId| #[trigger] p0.pool().contains_key(id) && id != qid
            ==> crate::ports::kad::query::advanced(p0.pool()[id], p1.pool()[id]),
        crate::ports::kad::query::contacted(p0.pool()[qid], qv, peer),
        p1.pool()[qid].keeps(&qv), p1.pool()[qid].emitted() == qv.emitted(),
        sent_one(pend0, iss0, ns, pend1, iss1, peer_rank(peer), qid.idx(), qv.looks_up()),
    ensures puts_ok(p1, pend1, iss1),
{
    broadcast use crate::ports::kad::shims::libp2p_identity::axiom_peer_bytes_injective;
    reveal(puts_ok);
    let m = qid.idx();
    let rk = peer_rank(peer);
    assert(!iss0.contains_key(ns));
    assert forall|q: QueryId| #[trigger] p1.pool().contains_key(q)
        && (p1.pool()[q].spec_info() matches QueryInfo::PutRecord { phase: PutRecordPhase::PutRecord { .. }, .. })
        implies put_targets_ok(p1.pool()[q], q.idx(), pend1, iss1) by {
        let pq = p1.pool()[q];
        let q0 = p0.pool()[q];
        assert(p0.pool().contains_key(q));
        assert(put_targets_ok(q0, q.idx(), pend0, iss0));
        let em0 = q0.emitted().map(|p: PeerId| peer_rank(p));
        let em1 = pq.emitted().map(|p: PeerId| peer_rank(p));
        if q != qid {
            QueryId::lemma_idx_injective(q, qid);
            assert(q.idx() != m);
            assert(em1 =~= em0);
            assert forall|seq: nat| #[trigger] iss1.contains_key(seq) && iss1[seq].query == q.idx() && iss1[seq].kind is Put
                implies em1.contains(iss1[seq].peer) by { assert(seq != ns || iss1[ns].query == m); assert(iss0.contains_key(seq)); }
            assert forall|s1: nat, s2: nat| #[trigger] iss1.contains_key(s1) && #[trigger] iss1.contains_key(s2) && s1 != s2
                && iss1[s1].query == q.idx() && iss1[s1].kind is Put && iss1[s2].query == q.idx() && iss1[s2].kind is Put
                implies iss1[s1].peer != iss1[s2].peer by { assert(iss0.contains_key(s1) && iss0.contains_key(s2)); }
            assert forall|seq: nat| #[trigger] pend1.contains_key(seq) && pend1[seq].query == q.idx() && pend1[seq].kind is Put
                implies !acks_of(pq.spec_info()).contains(pend1[seq].peer) by { assert(pend0.contains_key(seq)); }
        } else {
            // the publication emitted `peer` just now
            lemma_pool_pq_ok(p0, meta, c, qid);
            assert(q0.spec_info() == pq.spec_info());
            assert(!q0.looks_up());
            assert(!q0.emitted().contains(peer) && qv.emitted() == q0.emitted().insert(peer));
            assert(!em0.contains(rk)) by {
                if em0.contains(rk) { let p = choose|p: PeerId| #[trigger] q0.emitted().contains(p) && peer_rank(p) == rk; assert(p == peer); }
            }
            assert forall|x: spec::PeerId| em1.contains(x) <==> #[trigger] em0.insert(rk).contains(x) by {
                if em1.contains(x) {
                    let p = choose|p: PeerId| #[trigger] pq.emitted().contains(p) && peer_rank(p) == x;
                    if p != peer { assert(q0.emitted().contains(p)); assert(em0.contains(x)); }
                }
                if em0.contains(x) {
                    let p = choose|p: PeerId| #[trigger] q0.emitted().contains(p) && peer_rank(p) == x;
                    assert(pq.emitted().contains(p));
                }
                if x == rk { assert(pq.emitted().contains(peer)); }
            }
            assert(em1 =~= em0.insert(rk));
            assert(acks_of(pq.spec_info()) == acks_of(q0.spec_info()));
            assert forall|seq: nat| #[trigger] iss1.contains_key(seq) && iss1[seq].query == m && iss1[seq].kind is Put
                implies em1.contains(iss1[seq].peer) by { if seq != ns { assert(iss0.contains_key(seq)); } }
            assert forall|s1: nat, s2: nat| #[trigger] iss1.contains_key(s1) && #[trigger] iss1.contains_key(s2) && s1 != s2
                && iss1[s1].query == m && iss1[s1].kind is Put && iss1[s2].query == m && iss1[s2].kind is Put
                implies iss1[s1].peer != iss1[s2].peer by {
                if s1 == ns { assert(iss0.contains_key(s2)); assert(em0.contains(iss0[s2].peer)); }
                else if s2 == ns { assert(iss0.contains_key(s1)); assert(em0.contains(iss0[s1].peer)); }
                else { assert(iss0.contains_key(s1) && iss0.contains_key(s2)); }
            }
            assert forall|seq: nat| #[trigger] pend1.contains_key(seq) && pend1[seq].query == m && pend1[seq].kind is Put
                implies !acks_of(pq.spec_info()).contains(pend1[seq].peer) by {
                if seq != ns { assert(pend0.contains_key(seq)); }
                else { assert(!acks_of(q0.spec_info()).contains(rk)); }
            }
        }
    }
}

/// [port, K3] What `pq_ok` says of a query of the pool, read through its identifier.
pub(crate) proof fn lemma_pool_pq_ok(pool: QueryPool, meta: Map<spec::QueryId, spec::Query>, c: spec::Config, id: QueryId)
    requires query_inv(pool, meta, c), pool.pool().contains_key(id),
    ensures meta.contains_key(id.idx()) && pq_ok(pool.pool()[id], meta[id.idx()]),
{
    reveal(query_inv);
    pool.lemma_at(id);
}

/// [port, K3-5] The providers `ps` are the node's for key `kv`, each live at reading `t`.
pub(crate) open spec fn providers_live(s: snode::Node, kv: spec::Key, ps: Seq<KadPeer>, t: nat) -> bool {
    forall|j: int| 0 <= j < ps.len() ==> {
        let kp = (kv, peer_rank((#[trigger] ps[j]).node_id));
        s.providers.contains_key(kp) && spec::live(s.providers[kp].expires, t)
    }
}

/// [port, K3-5, T9-call] `e.view().map(|e| e.node.value.clone().into_vec())` on an entry (`provider_peers`): the
/// addresses of a present or pending entry; the entry is not changed. Not specified otherwise (the addresses are no
/// part of the spec's view).
#[verifier::external_body]
fn entry_addrs_k3<'a>(e: &'a mut kbucket::Entry<'a, kbucket::Key<PeerId>, Addresses>) -> (r: Option<Vec<Multiaddr>>)
    ensures *e == *old(e),
{
    e.view().map(|e| e.node.value.clone().into_vec())
}

/// [port, K3-9, T9-call] `a.iter().cloned().collect::<Vec<_>>()` on a table entry's addresses (the transport's, D9): not
/// specified.
#[verifier::external_body]
fn addrs_vec_k3(a: &Addresses) -> Vec<Multiaddr> {
    a.iter().cloned().collect::<Vec<_>>()
}

/// [port, K3-9, T9-call] `v.extend(addrs.iter().cloned())` with a query's address book (the transport's, D9): not
/// specified.
#[verifier::external_body]
fn extend_addrs_k3(v: &mut Vec<Multiaddr>, addrs: &crate::ports::kad::shims::smallvec::SmallVec<[Multiaddr; 8]>) {
    v.extend(addrs.iter().cloned())
}

/// [port, K3-4b, T9-call] `addrs.retain(|a| a != address)` on a query's address book (the transport's, D9): not
/// specified.
#[verifier::external_body]
fn retain_ne_k3(addrs: &mut crate::ports::kad::shims::smallvec::SmallVec<[Multiaddr; 8]>, address: &Multiaddr) {
    addrs.retain(|a| a != address)
}

/// [port, K3-4b, T9-call] `for addr in addrs.iter_mut() { if addr == old { *addr = new.clone(); } }` on a query's address
/// book (the transport's, D9): not specified.
#[verifier::external_body]
fn replace_eq_k3(addrs: &mut crate::ports::kad::shims::smallvec::SmallVec<[Multiaddr; 8]>, old: &Multiaddr, new: &Multiaddr) {
    for addr in addrs.iter_mut() {
        if addr == old {
            *addr = new.clone();
        }
    }
}

/// [port, K3-7] The spec's store for the code's store `st` and the ghost provenance `g` (as `node_view`).
pub(crate) open spec fn store_view(st: Map<spec::Key, Record>, g: Map<spec::Key, (Option<nat>, nat)>) -> Map<spec::Key, spec::Record> {
    Map::new(st.dom(), |k: spec::Key| record_view(st[k], g[k]))
}

/// [ghost-mirrors] When the replay's queries are the pool's reading of `meta` (a step's lemma states its log so), the
/// queries read from the replay are that reading, the view reads the same, and the queries' invariant carries over.
pub(crate) proof fn lemma_gqueries_norm<TStore: RecordStore>(b: Behaviour<TStore>, meta: Map<spec::QueryId, spec::Query>)
    requires gl::replay(b.gid(), b.glog@@).queries == queries_view(b.queries, meta),
    ensures
        b.gqueries_of() == queries_view(b.queries, meta),
        queries_view(b.queries, b.gqueries_of()) == queries_view(b.queries, meta),
        query_inv(b.queries, meta, b.gcfg@) ==> query_inv(b.queries, b.gqueries_of(), b.gcfg@),
{
    lemma_queries_view_idem(b.queries, meta);
    if query_inv(b.queries, meta, b.gcfg@) { lemma_query_inv_norm(b.queries, meta, b.gcfg@); }
}

/// [ghost-mirrors] When the replay's store is the store's view under the provenance `g`, the provenance read from the
/// replay gives that view: a step computes its `Store` field with `g`, logs it, and the view follows.
pub(crate) proof fn lemma_grec_of<TStore: RecordStore>(b: Behaviour<TStore>, g: Map<spec::Key, (Option<nat>, nat)>)
    requires gl::replay(b.gid(), b.glog@@).store == store_view(b.store.records_view(), g),
    ensures store_view(b.store.records_view(), b.grec_of()) == store_view(b.store.records_view(), g),
{
    let st = b.store.records_view();
    assert forall|k: spec::Key| st.dom().contains(k) implies #[trigger] record_view(st[k], b.grec_of()[k]) == record_view(st[k], g[k]) by {
        assert(store_view(st, g).contains_key(k));
        assert(b.grec_of()[k] == (store_view(st, g)[k].origin, store_view(st, g)[k].hops));
    }
    assert(store_view(st, b.grec_of()) =~= store_view(st, g));
}

/// [port, K3-7] The `Expire` segments of a record job's removals `rm` (snapshot copies it found expired at `tnow`, the
/// reading `now`) after the log `log`, whose replay's store is `st` with the ghost provenance `g`: one per key still
/// stored when its turn comes.
proof fn lemma_job_expires(c: spec::Config, id: spec::PeerId, log: Seq<gl::Entry>, now: nat, st: Map<spec::Key, Record>,
    g: Map<spec::Key, (Option<nat>, nat)>, rm: Seq<Record>, tnow: Instant) -> (l: Seq<gl::Entry>)
    requires
        gl::log_inv(c, id, log), gl::fully_closed(log), gl::replay(id, log).store == store_view(st, g),
        crate::ports::kad::surface::views::time_of(tnow) == now,
        // [fix, KAD-04] the record stored under each key, when its turn came, had expired
        forall|i: int| 0 <= i < rm.len() ==> crate::ports::kad::jobs::removed_expired(
            crate::ports::kad::jobs::remove_recs(st, #[trigger] rm.take(i)), rm[i], tnow),
    ensures
        gl::log_inv(c, id, l), gl::fully_closed(l), gl::log_grows(log, l),
        crate::ports::kad::surface::inputs::quiet(log, l), // [IOMatch-in]
        gl::replay(id, l) == (snode::Node { store: store_view(crate::ports::kad::jobs::remove_recs(st, rm), g), ..gl::replay(id, log) }),
    decreases rm.len(),
{
    broadcast use crate::ports::kad::surface::inputs::group_quiet; // [IOMatch-in] what follows logs no packet consumed
    if rm.len() == 0 {
        assert(store_view(crate::ports::kad::jobs::remove_recs(st, rm), g) == store_view(st, g));
        log
    } else {
        assert forall|i: int| 0 <= i < rm.drop_last().len() implies crate::ports::kad::jobs::removed_expired(
            crate::ports::kad::jobs::remove_recs(st, #[trigger] rm.drop_last().take(i)), rm.drop_last()[i], tnow) by {
            assert(rm.drop_last().take(i) =~= rm.take(i));
            assert(crate::ports::kad::jobs::removed_expired(crate::ports::kad::jobs::remove_recs(st, rm.take(i)), rm[i], tnow));
        }
        let l1 = lemma_job_expires(c, id, log, now, st, g, rm.drop_last(), tnow);
        let st1 = crate::ports::kad::jobs::remove_recs(st, rm.drop_last());
        let k = crate::ports::kad::surface::views::key_view(rm.last().key);
        let v1 = gl::replay(id, l1);
        if st1.contains_key(k) {
            // `Expire`'s guard: the record stored under the key now has expired ([fix, KAD-04] the job checks it; it
            // tested its snapshot copy before, KG31)
            assert(rm.take(rm.len() - 1) =~= rm.drop_last());
            assert(crate::ports::kad::jobs::removed_expired(st1, rm[rm.len() - 1], tnow));
            broadcast use crate::ports::kad::surface::views::axiom_ticks_nonneg;
            assert(v1.store[k] == record_view(st1[k], g[k]));
            assert(!spec::live(v1.store[k].expires, now));
            let fs = seq![gl::Field::Store(v1.store.remove(k))];
            assert(gl::apply_sets(v1, fs) == (snode::Node { store: v1.store.remove(k), ..v1 })) by {
                assert(fs.drop_last() =~= Seq::<gl::Field>::empty());
                assert(gl::apply_sets(v1, fs.drop_last()) == v1);
            }
            gl::lemma_local_seg(c, id, l1, now, fs, snode::Step::Expire { key: k });
            assert(store_view(st1.remove(k), g) =~= v1.store.remove(k));
            gl::local_seg(l1, now, fs, snode::Step::Expire { key: k })
        } else {
            assert(store_view(st1.remove(k), g) =~= store_view(st1, g));
            l1
        }
    }
}

/// [fix, KAD-04] A snapshot copy that is still the stored record (`still_stored`) is a record the node may publish.
proof fn lemma_still_stored(st: Map<spec::Key, Record>, g: Map<spec::Key, (Option<nat>, nat)>, r: Record)
    requires crate::ports::kad::jobs::still_stored(st, r),
    ensures snode::query_record_source(snode::Node { store: store_view(st, g), ..arbitrary() },
        record_view(r, g[crate::ports::kad::surface::views::key_view(r.key)])),
{
    let k = crate::ports::kad::surface::views::key_view(r.key);
    let sv = store_view(st, g);
    assert(sv.contains_key(k) && sv[k] == record_view(st[k], g[k]));
    assert(record_view(r, g[k]) == (spec::Record { expires: record_view(r, g[k]).expires, ..sv[k] }));
}

/// [fix, KAD-01] A reply the dispatcher let through (`body_matches`) matches the kind of the requests its query sends
/// at its current step (`step_kind`, which `step_ok` gives every request of that step): what KG28 assumed.
proof fn lemma_reply_kind(pq: Query, mq: spec::Query, body: spec::Body, record: Option<Record>, pkt: spec::Packet)
    requires
        pq_ok(pq, mq), body_matches(pq.spec_info(), body, record),
        match body {
            spec::Body::GetValueResp { closer, .. } => pkt.body matches spec::Body::GetValueResp { record: rec, closer: cl }
                && cl == closer && crate::ports::kad::surface::transport::delivers_reply_record(pkt, rec, record),
            _ => pkt.body == body,
        },
    ensures spec::request_matches(crate::protocol::Kademlia::node_inv::step_kind(mq), pkt.body),
{
}

/// [port, K3-4b] A response arm pushes an application event (`OutboundQueryProgressed`) for query `qid` of pool `p0`: a
/// GET_VALUE reply with a record, for a record query; a GET_PROVIDERS reply, for a providers query.
/// [fix, KAD-18] Only for a reply the query takes (`takes`): the arms report nothing else.
pub(crate) open spec fn reports_output(p0: QueryPool, qid: QueryId, src: spec::PeerId, body: spec::Body, record: Option<Record>) -> bool {
    p0.pool().contains_key(qid) && crate::ports::kad::query::takes(p0.pool()[qid], src) && match (p0.pool()[qid].spec_info(), body) {
        (QueryInfo::GetRecord { .. }, spec::Body::GetValueResp { .. }) => record is Some,
        (QueryInfo::GetProviders { .. }, spec::Body::GetProvidersResp { .. }) => true,
        _ => false,
    }
}

/// [port, K3-5] The peers a reply reports, other than the node, as the spec's peers (`discovered`'s filter).
pub(crate) open spec fn reported(peers: Seq<&KadPeer>, me: PeerId) -> Set<spec::PeerId> {
    peers.map_values(|p: &KadPeer| peer_rank(p.node_id)).to_set().remove(peer_rank(me))
}

/// [port, K3-5] Peers as the spec's peers.
pub(crate) open spec fn ranks(s: Seq<PeerId>) -> Seq<spec::PeerId> { s.map_values(|p: PeerId| peer_rank(p)) }

/// [port, K3-5] The references `refs_k3` / `refs_chain_k3` collect report the peers of `v` followed by those of `w`.
pub(crate) proof fn lemma_reported_refs(peers: Seq<&KadPeer>, v: Seq<KadPeer>, me: PeerId, w: Seq<KadPeer>)
    requires
        peers.len() == v.len() + w.len(),
        forall|i: int| 0 <= i < v.len() ==> *(#[trigger] peers[i]) == v[i],
        forall|i: int| 0 <= i < w.len() ==> *(#[trigger] peers[v.len() + i]) == w[i],
    ensures
        reported(peers, me) == (v.map_values(|p: KadPeer| peer_rank(p.node_id))
            + w.map_values(|p: KadPeer| peer_rank(p.node_id))).to_set().remove(peer_rank(me)),
{
    let a = peers.map_values(|p: &KadPeer| peer_rank(p.node_id));
    let b = v.map_values(|p: KadPeer| peer_rank(p.node_id)) + w.map_values(|p: KadPeer| peer_rank(p.node_id));
    assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
        if i < v.len() { assert(*peers[i] == v[i]); } else { assert(*peers[v.len() + (i - v.len())] == w[i - v.len()]); }
    }
    assert(a =~= b);
}

/// [port, K3-5] `learn_cands` over a set of reported peers (it reads only the set).
pub(crate) open spec fn learn_set(c: Map<spec::PeerId, spec::Cand>, src: spec::PeerId, cs: Set<spec::PeerId>)
    -> Map<spec::PeerId, spec::Cand>
{
    Map::new(c.dom().union(cs), |x: spec::PeerId| if x == src { spec::Cand::Succeeded }
        else if c.contains_key(x) { c[x] } else { spec::Cand::NotContacted })
}

/// [port, K7-2] A disjoint lookup's paths after a reply from `src` reporting the peers `cs` (`on_success`; the spec's
/// `learn_paths`): when the union view waited for `src` (`aw`), the owner's path, which has not finished, learns the
/// reply and every other path waiting for `src` learns it answered; otherwise the paths stay.
pub(crate) open spec fn paths_learnt(q0: Query, q1: Query, src: spec::PeerId, cs: Set<spec::PeerId>, aw: bool) -> bool {
    &&& q1.npaths() == q0.npaths() && q1.owner() == q0.owner()
    &&& aw && q0.is_disjoint() ==> q0.owner().contains_key(src) && q0.owner()[src] < q0.npaths()
    &&& learnt_each(q0, q1, src, cs, aw)
}

/// [port, K7-2] Each path of `paths_learnt`.
pub(crate) open spec fn learnt_each(q0: Query, q1: Query, src: spec::PeerId, cs: Set<spec::PeerId>, aw: bool) -> bool {
    forall|i: int| 0 <= i < q1.npaths() ==> #[trigger] learnt_at(q0, q1, src, cs, aw, i)
}

/// [port, K7-2] Path `i` of `paths_learnt`.
pub(crate) open spec fn learnt_at(q0: Query, q1: Query, src: spec::PeerId, cs: Set<spec::PeerId>, aw: bool, i: int) -> bool {
    &&& q1.path_done(i) == q0.path_done(i)
    &&& q1.path_cands(i) == (if !aw { q0.path_cands(i) }
            else if i == q0.owner()[src] as int { if q0.path_done(i) { q0.path_cands(i) } else { learn_set(q0.path_cands(i), src, cs) } }
            else { crate::ports::kad::query::cands_outcome(q0.path_cands(i), q0.path_done(i), src, spec::Cand::Succeeded) })
}

/// [port, K7-2] A disjoint lookup's paths after the request to `src` failed (`on_failure`; the spec's `outcome_paths`):
/// when the union view changed (it waited for `src`), every path waiting for `src` fails it; otherwise the paths stay.
pub(crate) open spec fn paths_failed(q0: Query, q1: Query, src: spec::PeerId) -> bool {
    &&& q1.npaths() == q0.npaths() && q1.owner() == q0.owner()
    &&& crate::ports::kad::query::failure_paths(q0, q1, src)
}

/// [port, K7-2] After a reply, the finished paths are as they were ([fix, KAD-10] the owner's path too: finished, it learns nothing).
pub(crate) proof fn lemma_learnt_frame(q0: Query, q1: Query, src: spec::PeerId, cs: Set<spec::PeerId>, aw: bool)
    requires paths_learnt(q0, q1, src, cs, aw),
    ensures
        done_kept(q0, q1),
        !aw ==> q1.npaths() == q0.npaths() && q1.owner() == q0.owner()
            && forall|i: int| #![trigger q1.path_cands(i)] #![trigger q1.path_done(i)] 0 <= i < q1.npaths()
                ==> q1.path_cands(i) == q0.path_cands(i) && q1.path_done(i) == q0.path_done(i),
{
    q0.lemma_cands_lookup();
    assert forall|i: int| 0 <= i < q1.npaths() implies #[trigger] kept_at(q0, q1, i) by {
        assert(learnt_at(q0, q1, src, cs, aw, i));
        if aw && q0.path_done(i) && q0.is_disjoint() && i != q0.owner()[src] as int { // [fix, KAD-10] a finished owner learns nothing
            assert(crate::ports::kad::query::cands_outcome(q0.path_cands(i), true, src, spec::Cand::Succeeded) == q0.path_cands(i));
        }
    }
    if !aw {
        assert forall|i: int| #![trigger q1.path_cands(i)] #![trigger q1.path_done(i)] 0 <= i < q1.npaths()
            implies q1.path_cands(i) == q0.path_cands(i) && q1.path_done(i) == q0.path_done(i) by {
            assert(learnt_at(q0, q1, src, cs, aw, i));
        }
    }
}

/// [port, K7-2] `on_failure`'s contract on the paths is `paths_failed`.
pub(crate) proof fn lemma_failure_paths(q0: Query, q1: Query, src: spec::PeerId)
    requires
        q1.owner() == q0.owner(), q1.npaths() == q0.npaths(), crate::ports::kad::query::failure_paths(q0, q1, src),
    ensures paths_failed(q0, q1, src),
{
}

/// [port, K7-2] `paths_learnt` reads the queries through their iterators (and `aw` through the union view).
pub(crate) proof fn lemma_learnt_transfer(q0: Query, q0b: Query, q1: Query, q1b: Query, src: spec::PeerId,
    cs: Set<spec::PeerId>, aw: bool)
    requires
        q0b.peers.peer_iter == q0.peers.peer_iter, q1b.peers.peer_iter == q1.peers.peer_iter,
        paths_learnt(q0, q1, src, cs, aw),
    ensures paths_learnt(q0b, q1b, src, cs, aw),
{
    assert forall|i: int| 0 <= i < q1b.npaths() implies #[trigger] learnt_at(q0b, q1b, src, cs, aw, i) by {
        assert(learnt_at(q0, q1, src, cs, aw, i));
    }
}

/// [port, K7-2] `on_success`'s contract on the paths is `paths_learnt` (`cl` the reported peers, learnt as the set `cs`).
pub(crate) proof fn lemma_success_paths(q0: Query, q1: Query, src: spec::PeerId, cl: Seq<spec::PeerId>, cs: Set<spec::PeerId>)
    requires
        q1.owner() == q0.owner(), q1.npaths() == q0.npaths(),
        q0.is_disjoint() && q1.cands() != q0.cands() ==> q0.owner().contains_key(src) && q0.owner()[src] < q0.npaths(),
        crate::ports::kad::query::success_paths(q0, q1, src, cl),
        forall|c: Map<spec::PeerId, spec::Cand>| #[trigger] crate::ports::kad::query::learn_cands(c, src, cl) == learn_set(c, src, cs),
        (crate::ports::kad::query::takes(q0, src))
            ==> q1.cands() == learn_set(q0.cands(), src, cs),
        !(crate::ports::kad::query::takes(q0, src))
            ==> q1.cands() == q0.cands(),
    ensures paths_learnt(q0, q1, src, cs, crate::ports::kad::query::takes(q0, src)),
{
    let aw = crate::ports::kad::query::takes(q0, src);
    if aw {
        assert(learn_set(q0.cands(), src, cs).contains_key(src));
        assert(q1.cands()[src] == spec::Cand::Succeeded);
        assert(q1.cands() != q0.cands());
    }
    assert forall|i: int| 0 <= i < q1.npaths() implies #[trigger] learnt_at(q0, q1, src, cs, aw, i) by {
        assert(q1.path_done(i) == q0.path_done(i));
        if aw && i == q0.owner()[src] as int {
            assert(crate::ports::kad::query::learn_cands(q0.path_cands(i), src, cl) == learn_set(q0.path_cands(i), src, cs));
        }
    }
    assert(learnt_each(q0, q1, src, cs, aw));
}

/// [port, K7-2] After a failure, the finished paths are as they were.
pub(crate) proof fn lemma_failed_frame(q0: Query, q1: Query, src: spec::PeerId)
    requires paths_failed(q0, q1, src),
    ensures done_kept(q0, q1),
{
    assert forall|i: int| 0 <= i < q1.npaths() implies #[trigger] kept_at(q0, q1, i) by {
        assert(q1.path_done(i) == q0.path_done(i));
        assert(q1.path_cands(i) == (if q1.cands() == q0.cands() { q0.path_cands(i) } else {
            crate::ports::kad::query::cands_outcome(q0.path_cands(i), q0.path_done(i), src, spec::Cand::Failed) }));
        if q0.path_done(i) && q1.cands() != q0.cands() {
            assert(crate::ports::kad::query::cands_outcome(q0.path_cands(i), q0.path_done(i), src, spec::Cand::Failed) == q0.path_cands(i));
        }
    }
}

/// [port, K7-2] After a failure that left the union view as it was, the paths are as they were.
pub(crate) proof fn lemma_failed_same(q0: Query, q1: Query, src: spec::PeerId)
    requires paths_failed(q0, q1, src), q1.cands() == q0.cands(), q1.is_disjoint() == q0.is_disjoint(),
    ensures q1.same_paths(&q0),
{
    assert forall|i: int| #![trigger q1.path_cands(i)] #![trigger q1.path_done(i)] 0 <= i < q1.npaths()
        implies q1.path_cands(i) == q0.path_cands(i) && q1.path_done(i) == q0.path_done(i) by {
        assert(q1.path_done(i) == q0.path_done(i));
    }
}

/// [port, K3-5] The peers `discovered_k3` collected are the reported ones, and learning from them is `learn_set`.
pub(crate) proof fn lemma_reported(peers: Seq<&KadPeer>, me: PeerId, cl: Seq<spec::PeerId>)
    requires
        forall|x: spec::PeerId| #[trigger] cl.contains(x)
            <==> exists|j: int| 0 <= j < peers.len() && #[trigger] peer_rank(peers[j].node_id) == x && peers[j].node_id != me,
    ensures
        cl.to_set() == reported(peers, me),
        forall|c: Map<spec::PeerId, spec::Cand>, src: spec::PeerId|
            #[trigger] crate::ports::kad::query::learn_cands(c, src, cl) == learn_set(c, src, reported(peers, me)),
{
    broadcast use crate::ports::kad::shims::libp2p_identity::axiom_peer_bytes_injective;
    let rs = peers.map_values(|p: &KadPeer| peer_rank(p.node_id));
    assert forall|x: spec::PeerId| cl.to_set().contains(x) <==> #[trigger] reported(peers, me).contains(x) by {
        if cl.to_set().contains(x) {
            assert(cl.contains(x));
            let j = choose|j: int| 0 <= j < peers.len() && #[trigger] peer_rank(peers[j].node_id) == x && peers[j].node_id != me;
            assert(rs[j] == x);
            assert(rs.to_set().contains(x));
        }
        if reported(peers, me).contains(x) {
            assert(rs.contains(x));
            let j = choose|j: int| 0 <= j < rs.len() && rs[j] == x;
            assert(peer_rank(peers[j].node_id) == x);
            assert(peers[j].node_id != me);
            assert(cl.contains(x));
        }
    }
    assert(cl.to_set() =~= reported(peers, me));
    assert forall|c: Map<spec::PeerId, spec::Cand>, src: spec::PeerId|
        #[trigger] crate::ports::kad::query::learn_cands(c, src, cl) == learn_set(c, src, reported(peers, me)) by {
        assert(crate::ports::kad::query::learn_cands(c, src, cl) =~= learn_set(c, src, reported(peers, me)));
    }
}

/// [port, K3-5] A lookup's info after a response: the same, or for a GET or GET_PROVIDERS query the same key with a
/// progress step that is not the last (the found flag, the counters and the caching candidates may change).
pub(crate) open spec fn info_ok(i0: QueryInfo, i1: QueryInfo) -> bool {
    match (i0, i1) {
        (QueryInfo::GetRecord { key: k0, .. }, QueryInfo::GetRecord { key: k1, step, .. }) => k0 == k1 && !step.last,
        (QueryInfo::GetProviders { key: k0, .. }, QueryInfo::GetProviders { key: k1, step, .. }) => k0 == k1 && !step.last,
        _ => i0 == i1,
    }
}

/// [port, K3-5] A lookup that answered a response agrees with its ghost record after `answered` (its kind, quorum, step and
/// activity unchanged), its info changed as `info_ok` allows.
pub(crate) proof fn lemma_pq_ok_info(q0: Query, q1: Query, mq: spec::Query, a: spec::Query, c: spec::Config)
    requires
        pq_ok(q0, mq), q0.looks_up(), !q0.spec_finished(),
        q1.looks_up() == q0.looks_up(), q1.members() == q0.members(), q1.spec_target() == q0.spec_target(),
        q1.is_disjoint() == q0.is_disjoint(), q1.npaths() == q0.npaths(), paths_ready(q1), // [port, K7-2]
        q1.spec_num_results() == q0.spec_num_results(), q1.spec_finished() == q0.spec_finished(),
        info_ok(q0.spec_info(), q1.spec_info()), q1.spec_phase() == q0.spec_phase(), // [fix, KAD-02]
        a.kind == mq.kind, a.required == mq.required, a.active == mq.active, a.step == mq.step,
        a.paths.len() == mq.paths.len(), // [port, K7-2]
    ensures
        pq_ok(q1, a), publishes_among_closest(q1, a, c), acks_of(q1.spec_info()) == acks_of(q0.spec_info()),
        q1.spec_info() is GetClosestPeers <==> q0.spec_info() is GetClosestPeers,
{
}

/// [port, K3-5] The pool after one query changed in a way that keeps the invariant with a new ghost record `a`: the
/// invariant holds and the spec's queries change at that query.
pub(crate) proof fn lemma_pool_set(p0: QueryPool, p1: QueryPool, qid: QueryId, meta: Map<spec::QueryId, spec::Query>,
    a: spec::Query, c: spec::Config)
    requires
        query_inv(p0, meta, c), p0.pool().contains_key(qid),
        p1.pool() == p0.pool().insert(qid, p1.pool()[qid]),
        p1.spec_config() == p0.spec_config(), p1.spec_next_id() == p0.spec_next_id(),
        p1.pool()[qid].wf(), p1.pool()[qid].spec_id() == qid,
        pq_ok(p1.pool()[qid], a), p1.pool()[qid].looks_up() ==> !p1.pool()[qid].spec_finished(),
        publishes_among_closest(p1.pool()[qid], a, c),
        p1.pool()[qid].looks_up() && !(p1.pool()[qid].spec_info() is GetClosestPeers)
            ==> p1.pool()[qid].spec_num_results() == c.replication,
    ensures
        query_inv(p1, meta.insert(qid.idx(), a), c), p1.wf(),
        queries_view(p1, meta.insert(qid.idx(), a)) == queries_view(p0, meta).insert(qid.idx(), query_view(p1.pool()[qid], a)),
{
    reveal(query_inv);
    p0.lemma_wf_ids();
    let m = qid.idx();
    let q1 = p1.pool()[qid];
    let meta1 = meta.insert(m, a);
    assert forall|q: QueryId| #[trigger] p1.pool().contains_key(q) implies p1.pool()[q].wf() && p1.pool()[q].spec_id() == q
        && q.idx() < p1.spec_next_id() by {
        if q != qid { assert(p0.pool().contains_key(q)); }
    }
    p1.lemma_wf_of();
    p0.lemma_at(qid);
    p1.lemma_at(qid);
    assert(p1.pool().dom() =~= p0.pool().dom().insert(qid));
    assert forall|m2: spec::QueryId| m2 != m implies #[trigger] p1.at(m2) == p0.at(m2) by {
        p1.lemma_at_insert(&p0, qid, m2);
    }
    assert forall|m2: spec::QueryId| #[trigger] meta1.contains_key(m2) implies m2 < p1.spec_next_id() by {
        if m2 != m { assert(meta.contains_key(m2)); }
    }
    assert forall|m2: spec::QueryId| #[trigger] p1.at(m2) is Some implies meta1.contains_key(m2) && pq_ok(p1.at(m2).unwrap(), meta1[m2])
        && (p1.at(m2).unwrap().looks_up() ==> !p1.at(m2).unwrap().spec_finished())
        && publishes_among_closest(p1.at(m2).unwrap(), meta1[m2], c)
        && (p1.at(m2).unwrap().looks_up() && !(p1.at(m2).unwrap().spec_info() is GetClosestPeers)
            ==> p1.at(m2).unwrap().spec_num_results() == c.replication) by {
        if m2 != m { assert(p0.at(m2) is Some); }
    }
    assert(query_inv(p1, meta1, c));
    assert(queries_view(p1, meta1) =~= queries_view(p0, meta).insert(m, query_view(q1, a))) by {
        assert forall|m2: spec::QueryId| #[trigger] queries_view(p1, meta1).contains_key(m2) && m2 != m
            implies queries_view(p1, meta1)[m2] == queries_view(p0, meta)[m2] by {
            assert(p1.at(m2) == p0.at(m2));
        }
    }
}

/// [port, K3-5] The pool after one query was informed of a request's outcome (`on_failure`, `on_success`): the query keeps
/// what `keeps` says and whether it has finished. The invariant holds and the spec's queries change at that query's view.
pub(crate) proof fn lemma_pool_updated(p0: QueryPool, p1: QueryPool, qid: QueryId, meta: Map<spec::QueryId, spec::Query>,
    c: spec::Config)
    requires
        query_inv(p0, meta, c), p0.pool().contains_key(qid),
        p1.pool() == p0.pool().insert(qid, p1.pool()[qid]),
        p1.spec_config() == p0.spec_config(), p1.spec_next_id() == p0.spec_next_id(),
        p1.pool()[qid].wf(), p1.pool()[qid].keeps(&p0.pool()[qid]),
        p1.pool()[qid].spec_finished() == p0.pool()[qid].spec_finished(),
        paths_ready(p1.pool()[qid]), // [port, K7-2]
    ensures
        query_inv(p1, meta, c), p1.wf(),
        meta.contains_key(qid.idx()), pq_ok(p0.pool()[qid], meta[qid.idx()]),
        p0.at(qid.idx()) == Some(p0.pool()[qid]), p1.at(qid.idx()) == Some(p1.pool()[qid]),
        queries_view(p1, meta) == queries_view(p0, meta).insert(qid.idx(), query_view(p1.pool()[qid], meta[qid.idx()])),
{
    reveal(query_inv);
    p0.lemma_wf_ids();
    let m = qid.idx();
    let q1 = p1.pool()[qid];
    assert forall|q: QueryId| #[trigger] p1.pool().contains_key(q) implies p1.pool()[q].wf() && p1.pool()[q].spec_id() == q
        && q.idx() < p1.spec_next_id() by {
        if q != qid { assert(p0.pool().contains_key(q)); }
    }
    p1.lemma_wf_of();
    p0.lemma_at(qid);
    p1.lemma_at(qid);
    assert(p1.pool().dom() =~= p0.pool().dom().insert(qid));
    assert forall|m2: spec::QueryId| m2 != m implies #[trigger] p1.at(m2) == p0.at(m2) by {
        p1.lemma_at_insert(&p0, qid, m2);
    }
    assert forall|m2: spec::QueryId| #[trigger] p1.at(m2) is Some implies meta.contains_key(m2) && pq_ok(p1.at(m2).unwrap(), meta[m2])
        && (p1.at(m2).unwrap().looks_up() ==> !p1.at(m2).unwrap().spec_finished())
        && publishes_among_closest(p1.at(m2).unwrap(), meta[m2], c)
        && (p1.at(m2).unwrap().looks_up() && !(p1.at(m2).unwrap().spec_info() is GetClosestPeers)
            ==> p1.at(m2).unwrap().spec_num_results() == c.replication) by {
        if m2 != m { assert(p0.at(m2) is Some); }
    }
    assert(query_inv(p1, meta, c));
    assert(queries_view(p1, meta) =~= queries_view(p0, meta).insert(m, query_view(q1, meta[m]))) by {
        assert forall|m2: spec::QueryId| #[trigger] queries_view(p1, meta).contains_key(m2) && m2 != m
            implies queries_view(p1, meta)[m2] == queries_view(p0, meta)[m2] by {
            assert(p1.at(m2) == p0.at(m2));
        }
    }
}

/// [port, K3-5] A pool that holds the same queries (`get_mut` found none): the invariant holds and the spec's queries are
/// unchanged.
pub(crate) proof fn lemma_pool_same(p0: QueryPool, p1: QueryPool, meta: Map<spec::QueryId, spec::Query>, c: spec::Config)
    requires
        query_inv(p0, meta, c), p1.pool() == p0.pool(),
        p1.spec_config() == p0.spec_config(), p1.spec_next_id() == p0.spec_next_id(),
    ensures query_inv(p1, meta, c), p1.wf(), queries_view(p1, meta) == queries_view(p0, meta),
{
    reveal(query_inv);
    p0.lemma_wf_ids();
    p1.lemma_wf_of();
    assert forall|m2: spec::QueryId| #[trigger] p1.at(m2) == p0.at(m2) by {
        if exists|id: QueryId| #[trigger] p0.pool().contains_key(id) && id.idx() == m2 {
            let id = choose|id: QueryId| #[trigger] p0.pool().contains_key(id) && id.idx() == m2;
            p0.lemma_at(id);
            p1.lemma_at(id);
        } else {
            p0.lemma_at_none(m2);
            p1.lemma_at_none(m2);
        }
    }
    assert(queries_view(p1, meta) =~= queries_view(p0, meta));
}

/// [port, K3] A query filed again under its identifier (`continue_fixed` after a step's end): the invariant holds and
/// the spec's queries are unchanged, the query reading as its ghost record.
pub(crate) proof fn lemma_refile(pool: QueryPool, p0: QueryPool, id: QueryId, meta: Map<spec::QueryId, spec::Query>,
    c: spec::Config)
    requires
        query_inv(p0, meta, c), p0.at(id.idx()) is None,
        pool.wf(), pool.spec_config() == p0.spec_config(), pool.spec_next_id() == p0.spec_next_id(),
        pool.pool().dom() == p0.pool().dom().insert(id),
        forall|q: QueryId| q != id && #[trigger] p0.pool().contains_key(q) ==> pool.pool()[q] == p0.pool()[q],
        meta.contains_key(id.idx()), pq_ok(pool.pool()[id], meta[id.idx()]),
        query_view(pool.pool()[id], meta[id.idx()]) == meta[id.idx()],
        publishes_among_closest(pool.pool()[id], meta[id.idx()], c),
        !pool.pool()[id].looks_up(),
    ensures
        query_inv(pool, meta, c), queries_view(pool, meta) == queries_view(p0, meta),
{
    reveal(query_inv);
    let m = id.idx();
    pool.lemma_at(id);
    assert forall|m2: spec::QueryId| m2 != m implies #[trigger] pool.at(m2) == p0.at(m2) by {
        pool.lemma_at_insert(&p0, id, m2);
    }
    assert(query_inv(pool, meta, c));
    assert(queries_view(pool, meta) =~= queries_view(p0, meta)) by {
        assert forall|m2: spec::QueryId| #[trigger] queries_view(pool, meta).contains_key(m2)
            implies queries_view(pool, meta)[m2] == queries_view(p0, meta)[m2] by {
            if m2 != m { assert(pool.at(m2) == p0.at(m2)); }
        }
    }
}

/// [port, K3] A ghost record changed while the pool does not hold the query: the invariant holds and the spec's queries
/// change accordingly.
pub(crate) proof fn lemma_meta_update(pool: QueryPool, meta: Map<spec::QueryId, spec::Query>, m: spec::QueryId,
    nq: spec::Query, c: spec::Config)
    requires query_inv(pool, meta, c), pool.at(m) is None, meta.contains_key(m),
    ensures
        query_inv(pool, meta.insert(m, nq), c),
        queries_view(pool, meta.insert(m, nq)) == queries_view(pool, meta).insert(m, nq),
        queries_view(pool, meta)[m] == meta[m],
{
    reveal(query_inv);
    let meta2 = meta.insert(m, nq);
    assert forall|m2: spec::QueryId| #[trigger] pool.at(m2) is Some implies meta2.contains_key(m2) && pq_ok(pool.at(m2).unwrap(), meta2[m2]) by {
        assert(m2 != m);
    }
    assert(queries_view(pool, meta2) =~= queries_view(pool, meta).insert(m, nq));
}

/// [fix, KAD-01] `matches_response`: the reply answers a request of the query's current phase.
pub(crate) open spec fn reply_matches(info: QueryInfo, ev: HandlerEvent) -> bool {
    match (info, ev) {
        (QueryInfo::GetRecord { key, .. }, HandlerEvent::GetRecordRes { record, .. }) => match record {
            Some(r) => r.key@ == key@,
            None => true,
        },
        (QueryInfo::GetProviders { .. }, HandlerEvent::GetProvidersRes { .. }) => true,
        (QueryInfo::PutRecord { record, phase: PutRecordPhase::PutRecord { .. }, .. }, HandlerEvent::PutRecordRes { key, value, .. }) =>
            key@ == record.key@ && value@ == record.value@,
        (QueryInfo::GetClosestPeers { .. }, HandlerEvent::FindNodeRes { .. }) => true,
        (QueryInfo::Bootstrap { .. }, HandlerEvent::FindNodeRes { .. }) => true,
        (QueryInfo::PutRecord { phase: PutRecordPhase::GetClosestPeers, .. }, HandlerEvent::FindNodeRes { .. }) => true,
        (QueryInfo::AddProvider { phase: AddProviderPhase::GetClosestPeers, .. }, HandlerEvent::FindNodeRes { .. }) => true,
        (_, HandlerEvent::QueryError { .. }) => true,
        _ => false,
    }
}

/// [fix, KAD-01] The same on the spec's reply body (a GET_VALUE reply's record given by `record`), as the response arms
/// log it.
pub(crate) open spec fn body_matches(info: QueryInfo, body: spec::Body, record: Option<Record>) -> bool {
    match (info, body) {
        (QueryInfo::GetRecord { key, .. }, spec::Body::GetValueResp { .. }) => match record {
            Some(r) => crate::ports::kad::surface::views::key_view(r.key) == crate::ports::kad::surface::views::key_view(key),
            None => true,
        },
        (QueryInfo::GetProviders { .. }, spec::Body::GetProvidersResp { .. }) => true,
        (QueryInfo::PutRecord { record, phase: PutRecordPhase::PutRecord { .. }, .. }, spec::Body::PutValueResp { key, value }) =>
            key == crate::ports::kad::surface::views::key_view(record.key) && value == crate::ports::kad::surface::views::value_of(record.value@),
        (QueryInfo::GetClosestPeers { .. }, spec::Body::FindNodeResp { .. }) => true,
        (QueryInfo::Bootstrap { .. }, spec::Body::FindNodeResp { .. }) => true,
        (QueryInfo::PutRecord { phase: PutRecordPhase::GetClosestPeers, .. }, spec::Body::FindNodeResp { .. }) => true,
        (QueryInfo::AddProvider { phase: AddProviderPhase::GetClosestPeers, .. }, spec::Body::FindNodeResp { .. }) => true,
        _ => false,
    }
}

// ===========================================================================
// [outputs 2026-10-15] The output coupling: every message queued for the handler is a `Send` the log records
// (`inv`), so what `poll_k3` hands the swarm is recorded (its ensures). The analogue of raft-rs's `wire_ok` and
// Mako's `sends_recorded`, for a core whose outputs wait in a queue.
// ===========================================================================

pub(crate) use crate::ports::kad::surface::transport::{queue_ok_seq, entry_ok};

/// [K3-10] The application event a response arm queues before `log_response` logs the reply: the record found, for a
/// record lookup's GET_VALUE reply with a record; the providers reported, for a providers lookup's GET_PROVIDERS reply.
pub(crate) open spec fn reports_event(e: Event, qid: QueryId, body: spec::Body, record: Option<Record>) -> bool {
    e matches Event::OutboundQueryProgressed { id, result, .. } && id == qid && match (result, body) {
        (QueryResult::GetRecord(Ok(GetRecordOk::FoundRecord(pr))), spec::Body::GetValueResp { .. }) => record == Some(pr.record),
        (QueryResult::GetProviders(Ok(GetProvidersOk::FoundProviders { providers, .. })), spec::Body::GetProvidersResp { providers: ps, .. }) =>
            providers@.map(|p: PeerId| peer_rank(p)) == ps,
        _ => false,
    }
}

/// [K3-10] The output the spec's `RecvResponse` pushes for the reply, as the arm's event must read it.
pub(crate) open spec fn response_output(o: spec::Output, qid: QueryId, body: spec::Body, record: Option<Record>) -> bool {
    match body {
        spec::Body::GetValueResp { .. } => record matches Some(rr) && crate::ports::kad::surface::outputs::found_output(o, qid.idx(), rr),
        spec::Body::GetProvidersResp { providers, .. } => o matches spec::Output::Providers { query, providers: ps, .. } && query == qid.idx() && ps == providers,
        _ => false,
    }
}

/// [A21] The node's log moves to `l`, a closed legal log that extends it (the port computes its segments as a
/// value): the one way this file changes the log (`record_to`, protocol/ghost_log_stepwise.rs).
pub(crate) proof fn glog_to(tracked g: &mut crate::protocol::ghost_log_handle::GLog<gl::KadNodeP>, c: spec::Config, id: spec::PeerId, l: Seq<gl::Entry>)
    requires
        old(g).consts() == c, old(g).start() == snode::init_node(id),
        gl::log_grows(old(g)@, l), gl::log_inv(c, id, l), gl::fully_closed(l),
        gl::fully_closed(old(g)@), // [experiment] the node's log is closed between its records
    ensures *g == crate::protocol::ghost_log_handle::GLog::<gl::KadNodeP>::spec_of_from(snode::init_node(id), l, c),
{
    // [experiment] recorded event by event: each segment's permission first, then its writes and messages
    crate::protocol::ghost_log_local::lemma_fully_closed_props::<gl::KadNodeP>(l);
    assert(old(g)@.is_prefix_of(l)) by { assert(old(g)@ =~= l.subrange(0, old(g)@.len() as int)); }
    crate::protocol::ghost_log_stepwise::record_to::<gl::KadNodeP>(g, l);
}

/// A queue extended by messages the (grown) log records stays certified.
/// [SR] The send interface (`docs/ghost-log/openraft/roadmap.md` §0.7, the rule): a message for the wire enters the
/// swarm queue here. The node's log (`glog`, the field itself) must already record it: `entry_ok`, for a message a
/// `Send` from this node to the peer whose body the message says. A segment is recorded whole and only as a step of
/// the specification (`gl::lemma_full_seg`), so a recorded message is certified. A free function: it is also called
/// while a query of the pool is borrowed.
/// [A24, KIO] The send wrapper: the message crosses to the send record here, with the packet `p` the log records for
/// it (`send_rec`: the caller names the `Send`, so the record holds the step's own packet and not another that says
/// the same).
pub(crate) fn hand_out(q: &mut VecDeque<ToSwarm<Event, HandlerIn>>, glog: &Tracked<crate::protocol::ghost_log_handle::GLog<gl::KadNodeP>>,
                       Tracked(gsent): Tracked<&mut crate::protocol::ghost_log_io::IoRec<crate::ports::kad::surface::io::Out>>,
                       x: ToSwarm<Event, HandlerIn>, Ghost(id): Ghost<spec::PeerId>, Ghost(p): Ghost<spec::Packet>)
    requires
        x matches ToSwarm::NotifyHandler { peer_id, event, .. } && crate::ports::kad::surface::transport::is_message(event)
            && crate::ports::kad::surface::io::send_rec(id, glog@@, peer_id, event, p),
        crate::ports::kad::surface::io::tx_ok(id, old(gsent)@, glog@@),
    ensures
        q@ == old(q)@.push(x),
        entry_ok(x, id, glog@@),
        x matches ToSwarm::NotifyHandler { peer_id, event, .. }
            && crate::protocol::ghost_log_io::sent_gains(old(gsent)@, gsent@, seq![(peer_id, event, p)]),
        crate::ports::kad::surface::io::tx_ok(id, gsent@, glog@@),
{
    let ghost peer = x->NotifyHandler_peer_id;
    let ghost ev = x->NotifyHandler_event;
    proof {
        crate::ports::kad::surface::io::lemma_send_rec_sent_ok(id, glog@@, peer, ev, p);
        let s0 = gsent@;
        gsent.cross(seq![(peer, ev, p)]);
        crate::ports::kad::surface::io::lemma_tx_ok_push(id, s0, glog@@, (peer, ev, p));
    }
    q.push_back(x)
}

/// [A24, KIO] The second way out: a request parked for a dial (`Query::pending_rpcs`), which a new connection's
/// handler is given (`preload_new_handler`). It crosses to the send record when it is parked and its step logged,
/// with the packet the log records for it.
pub(crate) proof fn park_recorded(tracked gsent: &mut crate::protocol::ghost_log_io::IoRec<crate::ports::kad::surface::io::Out>,
                                  id: spec::PeerId, log: Seq<gl::Entry>, peer: PeerId, ev: HandlerIn, p: spec::Packet)
    requires
        crate::ports::kad::surface::io::send_rec(id, log, peer, ev, p),
        crate::ports::kad::surface::io::tx_ok(id, old(gsent)@, log),
    ensures
        crate::protocol::ghost_log_io::sent_gains(old(gsent)@, gsent@, seq![(peer, ev, p)]),
        crate::ports::kad::surface::io::tx_ok(id, gsent@, log),
{
    let s0 = gsent@;
    gsent.cross(seq![(peer, ev, p)]);
    crate::ports::kad::surface::io::lemma_tx_ok_push(id, s0, log, (peer, ev, p));
}

pub(crate) proof fn lemma_queue_extend(q0: Seq<ToSwarm<Event, HandlerIn>>, q1: Seq<ToSwarm<Event, HandlerIn>>, id: spec::PeerId,
                                       l0: Seq<gl::Entry>, l1: Seq<gl::Entry>)
    requires
        queue_ok_seq(q0, id, l0), gl::log_grows(l0, l1),
        q0.len() <= q1.len(),
        forall|i: int| 0 <= i < q0.len() ==> q1[i] == #[trigger] q0[i],
        forall|i: int| q0.len() <= i < q1.len() ==> entry_ok(#[trigger] q1[i], id, l1),
    ensures queue_ok_seq(q1, id, l1),
{
    crate::ports::kad::surface::transport::lemma_queue_ok_grows(q0, id, l0, l1);
    crate::protocol::ghost_log_bind::lemma_bound_extend(q0, q1, l1, crate::ports::kad::surface::transport::entry_need(id));
}

/// [KCH] A queue entry that is the report of a record stored for `source`.
pub(crate) open spec fn put_report(x: ToSwarm<Event, HandlerIn>, source: PeerId) -> bool {
    x matches ToSwarm::GenerateEvent(Event::InboundRequest { request: InboundRequest::PutRecord { source: s, .. } }) && s == source
}

/// [KCH] The report of a stored record is certified by the echo recorded to its peer.
pub(crate) proof fn lemma_put_report_ok(x: ToSwarm<Event, HandlerIn>, id: spec::PeerId, log: Seq<gl::Entry>, p: spec::Packet, source: PeerId)
    requires put_report(x, source), gl::recorded(log, p), p.dst == peer_rank(source), p.body is PutValueResp,
    ensures entry_ok(x, id, log),
{
    crate::ports::kad::surface::outputs::lemma_inbound_ok_reply(x->GenerateEvent_0, log, p);
}

/// [KCH] A queue entry that is the report of a provider announcement.
pub(crate) open spec fn add_report(x: ToSwarm<Event, HandlerIn>) -> bool {
    x matches ToSwarm::GenerateEvent(Event::InboundRequest { request: InboundRequest::AddProvider { .. } })
}

/// [KCH] The report of a provider announcement is certified by the segment that received it, just closed.
pub(crate) proof fn lemma_add_report_ok(x: ToSwarm<Event, HandlerIn>, id: spec::PeerId, log: Seq<gl::Entry>)
    requires add_report(x), log.len() > 0, crate::ports::kad::surface::outputs::inbound_need(InboundRequest::AddProvider { record: None })(log[log.len() - 1]),
    ensures entry_ok(x, id, log),
{
    crate::ports::kad::surface::outputs::lemma_inbound_ok_last(x->GenerateEvent_0, log);
}

/// The queue after its head is taken stays certified, and the head was recorded.
pub(crate) proof fn lemma_queue_pop(q0: Seq<ToSwarm<Event, HandlerIn>>, q1: Seq<ToSwarm<Event, HandlerIn>>, id: spec::PeerId, log: Seq<gl::Entry>)
    requires
        queue_ok_seq(q0, id, log), q0.len() > 0,
        q1.len() == q0.len() - 1,
        forall|i: int| 0 <= i < q1.len() ==> #[trigger] q1[i] == q0[i + 1],
    ensures
        queue_ok_seq(q1, id, log),
        entry_ok(q0[0], id, log),
{
    crate::protocol::ghost_log_bind::lemma_bound_pop(q0, q1, log, crate::ports::kad::surface::transport::entry_need(id));
}

/// [port, K3] The request `to_request` builds for a query with info `info` and identifier `query_id` ([fix, KAD-02] the
/// request carries the query's phase as well, `QueryPhaseId`).
pub(crate) open spec fn request_of(info: QueryInfo, query_id: QueryId, r: HandlerIn) -> bool {
    match info {
        QueryInfo::GetClosestPeers { key, .. } => r matches HandlerIn::FindNodeReq { key: k, query_id: id }
            && k@ == key@ && id.query == query_id,
        QueryInfo::GetProviders { key, .. } => r matches HandlerIn::GetProvidersReq { key: k, query_id: id }
            && k@ == key@ && id.query == query_id,
        QueryInfo::AddProvider { key, phase: AddProviderPhase::GetClosestPeers, .. } =>
            r matches HandlerIn::FindNodeReq { key: k, query_id: id } && k@ == key@ && id.query == query_id,
        QueryInfo::AddProvider { key, phase: AddProviderPhase::AddProvider { provider_id, external_addresses, .. }, .. } =>
            r matches HandlerIn::AddProvider { key: k, provider: p, query_id: id } && k@ == key@ && id.query == query_id
            && p.node_id == provider_id && p.multiaddrs@ == external_addresses@,
        QueryInfo::GetRecord { key, .. } => r matches HandlerIn::GetRecord { key: k, query_id: id }
            && k@ == key@ && id.query == query_id,
        QueryInfo::PutRecord { record, phase: PutRecordPhase::GetClosestPeers, .. } =>
            r matches HandlerIn::FindNodeReq { key: k, query_id: id } && k@ == record.key@ && id.query == query_id,
        QueryInfo::PutRecord { record, phase: PutRecordPhase::PutRecord { .. }, .. } =>
            r matches HandlerIn::PutRecord { record: rr, query_id: id } && rr == record && id.query == query_id,
        // [port, K7-1] a bootstrap phase asks for the peers closest to its target's peer identity
        QueryInfo::Bootstrap { peer, .. } => r matches HandlerIn::FindNodeReq { key: k, query_id: id }
            && k@ == crate::ports::kad::shims::libp2p_identity::peer_bytes(peer) && id.query == query_id,
    }
}

/// [port, K3] The time of an action that reads no clock (§1): some time, unknown to the proof.
pub(crate) uninterp spec fn unread_now(log: Seq<gl::Entry>) -> nat;

/// [port, K3] A sequence of seeds for a lookup whose candidates are `cs`: distinct peers the table holds, exactly the
/// candidates. (The walk's own sequence is prophetic; a sequence with its properties is chosen instead, the order of
/// the `Seed` steps being immaterial.)
pub(crate) open spec fn seeds_ok(sq: Seq<spec::PeerId>, cs: Map<spec::PeerId, spec::Cand>,
    kb: KBucketsTable<kbucket::Key<PeerId>, Addresses>) -> bool {
    &&& sq.no_duplicates()
    &&& forall|i: int| 0 <= i < sq.len() ==> kb.holds(#[trigger] sq[i])
    &&& forall|x: spec::PeerId| #[trigger] cs.contains_key(x) <==> sq.contains(x)
}

/// [port, K3] An honest key's rank is its peer's.
pub(crate) proof fn lemma_honest_rank(k: kbucket::Key<PeerId>)
    requires kbucket::honest_key(k),
    ensures kbucket::key_rank(k) == peer_rank(k.spec_preimage()),
{
    kbucket::axiom_asref_key(&k);
    kbucket::axiom_honest_key(k);
    crate::ports::kad::surface::views::axiom_rank_of_peer_kb(k.spec_preimage());
}

/// [port, K3] The seeds of a walk over the table (`closest_keys`): distinct peers the table holds, and exactly the
/// peers of the walk's first `K_VALUE` keys.
pub(crate) proof fn lemma_seeds_of(rem: Seq<kbucket::Key<PeerId>>, kb: KBucketsTable<kbucket::Key<PeerId>, Addresses>)
    requires
        forall|i: int| 0 <= i < rem.len() ==> kbucket::honest_key(#[trigger] rem[i]) && kb.holds(kbucket::key_rank(rem[i])),
        rem.map_values(|k: kbucket::Key<PeerId>| kbucket::key_rank(k)).no_duplicates(),
    ensures
        seeds_of(rem).no_duplicates(),
        forall|i: int| 0 <= i < seeds_of(rem).len() ==> kb.holds(#[trigger] seeds_of(rem)[i]),
        forall|x: spec::PeerId| seeds_of(rem).contains(x) <==> exists|j: int| 0 <= j < rem.len() && j < 20
            && peer_rank((#[trigger] rem[j]).spec_preimage()) == x,
{
    let sd = seeds_of(rem);
    let n = if rem.len() < 20 { rem.len() as int } else { 20 };
    assert forall|i: int| 0 <= i < sd.len() implies #[trigger] sd[i] == kbucket::key_rank(rem[i]) && kb.holds(sd[i]) by {
        lemma_honest_rank(rem[i]);
    }
    assert(sd.no_duplicates()) by {
        assert forall|a: int, b: int| 0 <= a < sd.len() && 0 <= b < sd.len() && a != b implies sd[a] != sd[b] by {
            assert(sd[a] == kbucket::key_rank(rem[a]) && sd[b] == kbucket::key_rank(rem[b]));
            assert(rem.map_values(|k: kbucket::Key<PeerId>| kbucket::key_rank(k))[a] == kbucket::key_rank(rem[a]));
            assert(rem.map_values(|k: kbucket::Key<PeerId>| kbucket::key_rank(k))[b] == kbucket::key_rank(rem[b]));
        }
    }
    assert forall|x: spec::PeerId| sd.contains(x) <==> exists|j: int| 0 <= j < rem.len() && j < 20
        && peer_rank((#[trigger] rem[j]).spec_preimage()) == x by {
        if sd.contains(x) {
            let i = choose|i: int| 0 <= i < sd.len() && sd[i] == x;
            assert(peer_rank(rem[i].spec_preimage()) == x);
        }
        if exists|j: int| 0 <= j < rem.len() && j < 20 && peer_rank((#[trigger] rem[j]).spec_preimage()) == x {
            let j = choose|j: int| 0 <= j < rem.len() && j < 20 && peer_rank((#[trigger] rem[j]).spec_preimage()) == x;
            assert(sd[j] == x);
        }
    }
}

/// [port, K3] The peers a walk over the table gave are in the spec's table and are not the node.
pub(crate) proof fn lemma_seeds_in_table(kb: KBucketsTable<kbucket::Key<PeerId>, Addresses>, nt: Set<nat>, s: snode::Node,
    seeds: Seq<spec::PeerId>)
    requires
        kb.table_wf(), kb.local_rank() == s.id, s.table == table_of(nt, kb), touched_ok(nt, kb),
        forall|i: int| 0 <= i < seeds.len() ==> kb.holds(#[trigger] seeds[i]),
    ensures
        forall|i: int| 0 <= i < seeds.len() ==> #[trigger] seeds[i] != s.id && crate::protocol::Kademlia::routing::in_table(s, seeds[i]),
{
    assert forall|i: int| 0 <= i < seeds.len() implies #[trigger] seeds[i] != s.id
        && crate::protocol::Kademlia::routing::in_table(s, seeds[i]) by {
        let p = seeds[i];
        assert(kb.holds(p));
        let b = choose|b: int| 0 <= b < 256 && #[trigger] kb.bucket_view(b).entries.contains_key(p);
        kb.lemma_placed(b);
        lemma_bkt_table_of(s, nt, kb, b as nat);
    }
}

/// [port, K7-2] A query as it starts for the pool query `pq`: `f`, split into `pq`'s paths if it has disjoint ones.
pub(crate) open spec fn start_of(f: spec::Query, pq: Query) -> spec::Query {
    if pq.is_disjoint() { crate::ports::kad::query_log::split_query(f, pq.npaths()) } else { f }
}

/// [port, K7-2] A new lookup's paths: at least one, no owner, each with the lookup's candidates, none finished.
pub(crate) open spec fn fresh_paths(pq: Query) -> bool {
    pq.is_disjoint() ==> pq.npaths() >= 1 && pq.owner() == Map::<spec::PeerId, nat>::empty()
        && forall|i: int| 0 <= i < pq.npaths() ==> #[trigger] pq.path_cands(i) == pq.cands() && !pq.path_done(i)
}

/// [port, K7-2] `fresh_paths` from the pool's contract for a new lookup.
pub(crate) proof fn lemma_fresh_paths(pq: Query)
    requires
        pq.is_disjoint() ==> pq.npaths() >= 1 && pq.owner() == Map::<spec::PeerId, nat>::empty()
            && forall|i: int| 0 <= i < pq.npaths() ==> #[trigger] pq.path_cands(i) == pq.cands() && !pq.path_done(i),
    ensures fresh_paths(pq),
{
    if pq.is_disjoint() {
        assert forall|i: int| 0 <= i < pq.npaths() implies #[trigger] pq.path_cands(i) == pq.cands() && !pq.path_done(i) by {}
        // [StateMatch, coupling.md §20.5] spelled out: without it Z3 gives up on this query (incomplete quantifiers)
        // once `inv_body` is regrouped, although the query itself is unchanged
        assert(pq.npaths() >= 1 && pq.owner() == Map::<spec::PeerId, nat>::empty());
    }
    assert(fresh_paths(pq));
}

/// [port, K7-2] A seeded new lookup, read with its ghost record (`f` started, split if `pq` has paths, seeded with
/// `seeds`): the view's paths and owners are the record's.
pub(crate) proof fn lemma_fresh_view(pq: Query, f: spec::Query, seeds: Seq<spec::PeerId>)
    requires
        fresh_paths(pq), f.paths.len() == 0, f.owner == Map::<spec::PeerId, nat>::empty(),
        f.cands == Map::<spec::PeerId, spec::Cand>::empty(), f.referrer == Map::<spec::PeerId, Option<spec::PeerId>>::empty(),
        seeds.no_duplicates(),
        pq.looks_up() ==> pq.cands() == crate::ports::kad::query_log::seeded_all(start_of(f, pq), seeds).cands,
    ensures ({
        let mq = crate::ports::kad::query_log::seeded_all(start_of(f, pq), seeds);
        &&& query_view(pq, mq).paths == mq.paths && query_view(pq, mq).owner == mq.owner
        &&& mq.paths.len() == pq.npaths() && mq == (spec::Query { cands: mq.cands, referrer: mq.referrer, paths: mq.paths,
                ..start_of(f, pq) })
    }),
{
    let st = start_of(f, pq);
    let mq = crate::ports::kad::query_log::seeded_all(st, seeds);
    pq.lemma_cands_lookup();
    crate::ports::kad::query_log::lemma_seeded_all(st, seeds, arbitrary());
    if pq.is_disjoint() {
        crate::ports::kad::query_log::lemma_split_fresh(f, pq.npaths());
        crate::ports::kad::query_log::lemma_seeded_fresh(st, seeds);
        assert(query_view(pq, mq).paths =~= mq.paths) by {
            assert forall|i: int| 0 <= i < mq.paths.len() implies #[trigger] query_view(pq, mq).paths[i] == mq.paths[i] by {
                assert(mq.paths[i] == (spec::Path { cands: mq.cands, referrer: mq.referrer, done: false }));
                assert(pq.path_cands(i) == pq.cands());
            }
        }
    }
}

/// [port, K3] A query just filed under the next identifier: the invariant holds with its ghost record `mq` (the
/// seeded fresh query), and the spec's queries gain it.
pub(crate) proof fn lemma_new_query_view(pool: QueryPool, p0: QueryPool, r: QueryId, meta0: Map<spec::QueryId, spec::Query>,
    c: spec::Config, kind: spec::QueryKind, required: nat, seeds: Seq<spec::PeerId>)
    requires
        query_inv(p0, meta0, c),
        r.idx() == p0.spec_next_id(), pool.spec_next_id() == p0.spec_next_id() + 1,
        pool.wf(), pool.spec_config() == p0.spec_config(),
        pool.pool().dom() == p0.pool().dom().insert(r),
        forall|q: QueryId| q != r && #[trigger] p0.pool().contains_key(q) ==> pool.pool()[q] == p0.pool()[q],
        acks_of(pool.pool()[r].spec_info()) == Set::<spec::PeerId>::empty(),
        pool.pool()[r].looks_up() ==> (forall|x: spec::PeerId| #[trigger] pool.pool()[r].cands().contains_key(x) <==> seeds.contains(x)),
        pool.pool()[r].looks_up() ==> (forall|x: spec::PeerId| #[trigger] pool.pool()[r].cands().contains_key(x)
            ==> pool.pool()[r].cands()[x] == spec::Cand::NotContacted),
        !pool.pool()[r].looks_up() ==> seeds.len() == 0,
        pq_ok(pool.pool()[r], start_of(crate::ports::kad::query_log::fresh_query(kind, required), pool.pool()[r])), // [port, K7-2] split if disjoint
        fresh_paths(pool.pool()[r]), seeds.no_duplicates(),
        !pool.pool()[r].spec_finished(),
        pool.pool()[r].looks_up() || !(kind matches spec::QueryKind::Put { targets: None, .. }),
        pool.pool()[r].looks_up() && !(pool.pool()[r].spec_info() is GetClosestPeers)
            ==> pool.pool()[r].spec_num_results() == c.replication,
    ensures ({
        let mq = crate::ports::kad::query_log::seeded_all(start_of(crate::ports::kad::query_log::fresh_query(kind, required), pool.pool()[r]), seeds);
        &&& query_inv(pool, meta0.insert(r.idx(), mq), c)
        &&& queries_view(pool, meta0.insert(r.idx(), mq)) == queries_view(p0, meta0).insert(r.idx(), mq)
    }),
{
    reveal(query_inv);
    let q = r.idx();
    let f0 = crate::ports::kad::query_log::fresh_query(kind, required);
    let f = start_of(f0, pool.pool()[r]);
    let mq = crate::ports::kad::query_log::seeded_all(f, seeds);
    let meta = meta0.insert(q, mq);
    pool.lemma_at(r);
    p0.lemma_at(r);
    assert forall|m: spec::QueryId| m != q implies #[trigger] pool.at(m) == p0.at(m) by {
        pool.lemma_at_insert(&p0, r, m);
    }
    crate::ports::kad::query_log::lemma_seeded_all(f, seeds, 0);
    assert(!meta0.contains_key(q));
    if pool.pool()[r].looks_up() {
        assert forall|x: spec::PeerId| #[trigger] mq.cands.contains_key(x) <==> seeds.contains(x) by {
            crate::ports::kad::query_log::lemma_seeded_all(f, seeds, x);
        }
        assert forall|x: spec::PeerId| #[trigger] mq.cands.contains_key(x) implies mq.cands[x] == spec::Cand::NotContacted by {
            crate::ports::kad::query_log::lemma_seeded_all(f, seeds, x);
        }
        let pc = pool.pool()[r].cands();
        assert forall|x: spec::PeerId| #[trigger] pc.contains_key(x) <==> mq.cands.contains_key(x) by {
            crate::ports::kad::query_log::lemma_seeded_all(f, seeds, x);
        }
        assert forall|x: spec::PeerId| #[trigger] pc.contains_key(x) implies pc[x] == mq.cands[x] by {
            crate::ports::kad::query_log::lemma_seeded_all(f, seeds, x);
        }
        assert(pc =~= mq.cands);
    } else {
        assert(seeds =~= Seq::<spec::PeerId>::empty());
    }
    lemma_fresh_view(pool.pool()[r], f0, seeds); // [port, K7-2]
    assert(query_view(pool.pool()[r], mq) == mq);
    assert(query_inv(pool, meta, c));
    assert(queries_view(pool, meta) =~= queries_view(p0, meta0).insert(q, mq)) by {
        assert forall|m: spec::QueryId| #[trigger] queries_view(pool, meta).contains_key(m)
            implies queries_view(pool, meta)[m] == queries_view(p0, meta0).insert(q, mq)[m] by {
            if m != q { assert(pool.at(m) == p0.at(m)); }
        }
    }
}

/// [port, K7-1] A bootstrap query back in the pool under its identifier for its next phase (`continue_iter_closest`):
/// its ghost record is the ended phase continued for the new key and seeded (`Continue`, the seeds).
pub(crate) proof fn lemma_continue_view(pool: QueryPool, p0: QueryPool, r: QueryId, meta0: Map<spec::QueryId, spec::Query>,
    c: spec::Config, key: spec::Key, seeds: Seq<spec::PeerId>)
    requires
        query_inv(p0, meta0, c), p0.at(r.idx()) is None, meta0.contains_key(r.idx()),
        pool.spec_next_id() == p0.spec_next_id(),
        pool.wf(), pool.spec_config() == p0.spec_config(),
        pool.pool().dom() == p0.pool().dom().insert(r),
        forall|q: QueryId| q != r && #[trigger] p0.pool().contains_key(q) ==> pool.pool()[q] == p0.pool()[q],
        pool.pool()[r].spec_info() is Bootstrap, pool.pool()[r].looks_up(), !pool.pool()[r].spec_finished(),
        forall|x: spec::PeerId| #[trigger] pool.pool()[r].cands().contains_key(x) <==> seeds.contains(x),
        forall|x: spec::PeerId| #[trigger] pool.pool()[r].cands().contains_key(x) ==> pool.pool()[r].cands()[x] == spec::Cand::NotContacted,
        pq_ok(pool.pool()[r], start_of(crate::ports::kad::query_log::continued_query(meta0[r.idx()], key), pool.pool()[r])), // [port, K7-2]
        fresh_paths(pool.pool()[r]), seeds.no_duplicates(),
        pool.pool()[r].spec_num_results() == c.replication,
    ensures ({
        let mq = crate::ports::kad::query_log::seeded_all(start_of(crate::ports::kad::query_log::continued_query(meta0[r.idx()], key), pool.pool()[r]), seeds);
        &&& query_inv(pool, meta0.insert(r.idx(), mq), c)
        &&& queries_view(pool, meta0.insert(r.idx(), mq)) == queries_view(p0, meta0).insert(r.idx(), mq)
    }),
{
    reveal(query_inv);
    let q = r.idx();
    let f0 = crate::ports::kad::query_log::continued_query(meta0[q], key);
    let f = start_of(f0, pool.pool()[r]);
    let mq = crate::ports::kad::query_log::seeded_all(f, seeds);
    let meta = meta0.insert(q, mq);
    pool.lemma_at(r);
    p0.lemma_at(r);
    assert forall|m: spec::QueryId| m != q implies #[trigger] pool.at(m) == p0.at(m) by {
        pool.lemma_at_insert(&p0, r, m);
    }
    crate::ports::kad::query_log::lemma_seeded_all(f, seeds, 0);
    assert(pool.pool()[r].cands() == mq.cands) by {
        assert forall|x: spec::PeerId| #[trigger] mq.cands.contains_key(x) <==> seeds.contains(x) by {
            crate::ports::kad::query_log::lemma_seeded_all(f, seeds, x);
        }
        assert forall|x: spec::PeerId| #[trigger] mq.cands.contains_key(x) implies mq.cands[x] == spec::Cand::NotContacted by {
            crate::ports::kad::query_log::lemma_seeded_all(f, seeds, x);
        }
        let pc = pool.pool()[r].cands();
        assert forall|x: spec::PeerId| #[trigger] pc.contains_key(x) <==> mq.cands.contains_key(x) by {
            crate::ports::kad::query_log::lemma_seeded_all(f, seeds, x);
        }
        assert forall|x: spec::PeerId| #[trigger] pc.contains_key(x) implies pc[x] == mq.cands[x] by {
            crate::ports::kad::query_log::lemma_seeded_all(f, seeds, x);
        }
        assert(pc =~= mq.cands);
    }
    lemma_fresh_view(pool.pool()[r], f0, seeds); // [port, K7-2]
    assert(query_view(pool.pool()[r], mq) == mq);
    assert(query_inv(pool, meta, c));
    assert(queries_view(pool, meta) =~= queries_view(p0, meta0).insert(q, mq)) by {
        assert forall|m: spec::QueryId| #[trigger] queries_view(pool, meta).contains_key(m)
            implies queries_view(pool, meta)[m] == queries_view(p0, meta0).insert(q, mq)[m] by {
            if m != q { assert(pool.at(m) == p0.at(m)); }
        }
    }
}

/// [port, K3] A well-formed table is its own live table.
pub(crate) proof fn lemma_live_refl(k: KBucketsTable<kbucket::Key<PeerId>, Addresses>)
    requires k.table_wf(),
    ensures live_ok(k, k),
{
    reveal(live_ok);
    assert forall|j: int| #![trigger k.bucket_view(j)] 0 <= j < 256 implies exists|g: nat|
        #[trigger] crate::ports::kad::table_log::maint(k.bucket_view(j), k.bucket_view(j), g, k.spec_bucket_size()) by {
        crate::ports::kad::table_log::lemma_maint_refl(k.bucket_view(j), 0, k.spec_bucket_size());
    }
}

/// [port, K3] A walk over the buckets after the live table (each bucket applies its candidate at most) keeps it live:
/// what the application's `kbuckets()`/`kbucket()` iterators do once it drops them.
pub(crate) proof fn lemma_live_walk(t: KBucketsTable<kbucket::Key<PeerId>, Addresses>,
    k: KBucketsTable<kbucket::Key<PeerId>, Addresses>, k2: KBucketsTable<kbucket::Key<PeerId>, Addresses>)
    requires
        live_ok(t, k),
        k2.spec_local_key() == k.spec_local_key(), k2.spec_bucket_size() == k.spec_bucket_size(),
        k2.num_buckets() == k.num_buckets(),
        forall|j: int| 0 <= j < 256 ==> #[trigger] kbucket::bucket_maint(k.bucket_at(j), k2.bucket_at(j)),
    ensures live_ok(t, k2),
{
    reveal(live_ok);
    k.lemma_table_maint(&k2);
    assert forall|j: int| #![trigger k2.bucket_view(j)] 0 <= j < 256 implies exists|g: nat|
        #[trigger] crate::ports::kad::table_log::maint(t.bucket_view(j), k2.bucket_view(j), g, t.spec_bucket_size()) by {
        assert(k.bucket_view(j) == k.bucket_view(j));
        let g1 = choose|g: nat| #[trigger] crate::ports::kad::table_log::maint(t.bucket_view(j), k.bucket_view(j), g, t.spec_bucket_size());
        assert(crate::ports::kad::table_log::maint(k.bucket_view(j), k2.bucket_view(j), k2.bucket_at(j).spec_gnow(), k.spec_bucket_size()));
        crate::ports::kad::table_log::lemma_maint_compose(t.bucket_view(j), k.bucket_view(j), k2.bucket_view(j), g1,
            k2.bucket_at(j).spec_gnow(), t.spec_bucket_size());
    }
}

/// [port, K3] With the touched buckets in order, the spec's bucket `b` is the code's.
pub(crate) proof fn lemma_bkt_table_of(s: snode::Node, touched: Set<nat>, kb: KBucketsTable<kbucket::Key<PeerId>, Addresses>, b: nat)
    requires s.table == table_of(touched, kb), touched_ok(touched, kb), b < 256,
    ensures crate::protocol::Kademlia::routing::bkt(s, b) == kb.bucket_view(b as int),
{
}

/// [port, K3] The log after a lookup through the entry API: bucket `i`'s maintenance at its reading `g` (it became
/// `mid`), then the entry's change at `now` (it became `op` and the application's peers `man`, as `step`), then the
/// candidate's drop if the change also dropped it (the bucket is `fin`).
pub(crate) open spec fn entry_log(id: spec::PeerId, log: Seq<gl::Entry>, i: nat, mid: spec::Bucket, g: nat, op: spec::Bucket,
    fin: spec::Bucket, man: Set<spec::PeerId>, now: nat, step: snode::Step) -> Seq<gl::Entry>
{
    let l1 = crate::ports::kad::table_log::bucket_log(id, log, i, mid, g,
        crate::ports::kad::table_log::maint_step(crate::protocol::Kademlia::routing::bkt(gl::replay(id, log), i), mid, i));
    let l2 = crate::ports::kad::table_log::op_log(id, l1, i, op, man, now, step);
    crate::ports::kad::table_log::bucket_log(id, l2, i, fin, now, snode::Step::DropPending { bucket: i })
}

/// [port, K3] A lookup through the entry API, logged: the maintenance segment, then the entry's segment.
pub(crate) proof fn lemma_entry_log(c: spec::Config, id: spec::PeerId, log: Seq<gl::Entry>, touched: Set<nat>,
    t0: KBucketsTable<kbucket::Key<PeerId>, Addresses>, t1: KBucketsTable<kbucket::Key<PeerId>, Addresses>,
    i: nat, mid: spec::Bucket, g: nat, op: spec::Bucket, fin: spec::Bucket, man: Set<spec::PeerId>, now: nat, step: snode::Step)
    requires
        gl::log_inv(c, id, log), gl::fully_closed(log),
        gl::replay(id, log).table == table_of(touched, t0), touched_ok(touched, t0), i < 256,
        crate::ports::kad::table_log::maint(t0.bucket_view(i as int), mid, g, c.bucket_size),
        !(op == mid && man == gl::replay(id, log).manual) ==> snode::node_step(c, now,
            crate::ports::kad::table_log::with_bucket(gl::replay(id, log), i, mid),
            snode::Node { manual: man, ..crate::protocol::Kademlia::routing::set_bkt(
                crate::ports::kad::table_log::with_bucket(gl::replay(id, log), i, mid), i, op) },
            None, Set::<spec::Packet>::empty(), step),
        fin == op || fin == (spec::Bucket { pending: None, ..op }),
        t1.bucket_view(i as int) == fin,
        forall|j: int| 0 <= j < 256 && j != i ==> #[trigger] t1.bucket_view(j) == t0.bucket_view(j),
    ensures ({
        let l = entry_log(id, log, i, mid, g, op, fin, man, now, step);
        &&& gl::log_inv(c, id, l) && gl::log_grows(log, l)
        &&& gl::fully_closed(l)
        &&& gl::replay(id, l) == (snode::Node { table: table_of(gl::replay(id, l).table.dom(), t1), manual: man,
                ..gl::replay(id, log) })
        &&& touched_ok(gl::replay(id, l).table.dom(), t1)
        &&& crate::ports::kad::surface::inputs::quiet(log, l) // [IOMatch-in] no packet consumed
    }),
{
    let s = gl::replay(id, log);
    lemma_bkt_table_of(s, touched, t0, i);
    crate::ports::kad::table_log::lemma_maint_log(c, id, log, i, mid, g, c.bucket_size);
    let step1 = crate::ports::kad::table_log::maint_step(crate::protocol::Kademlia::routing::bkt(s, i), mid, i);
    let l1 = crate::ports::kad::table_log::bucket_log(id, log, i, mid, g, step1);
    let s1 = crate::ports::kad::table_log::with_bucket(s, i, mid);
    crate::ports::kad::table_log::lemma_with_bucket(s, i, mid);
    crate::ports::kad::table_log::lemma_op_log(c, id, l1, i, op, man, now, step);
    let l2 = crate::ports::kad::table_log::op_log(id, l1, i, op, man, now, step);
    let s2 = crate::ports::kad::table_log::with_op(s1, i, op, man);
    crate::ports::kad::table_log::lemma_with_op(s1, i, op, man);
    crate::ports::kad::table_log::lemma_bucket_log(c, id, l2, i, fin, now, snode::Step::DropPending { bucket: i });
    crate::ports::kad::table_log::lemma_bucket_log_quiet(id, log, i, mid, g, step1); // [IOMatch-in]
    crate::ports::kad::table_log::lemma_op_log_quiet(id, l1, i, op, man, now, step);
    crate::ports::kad::table_log::lemma_bucket_log_quiet(id, l2, i, fin, now, snode::Step::DropPending { bucket: i });
    crate::ports::kad::surface::inputs::lemma_quiet_trans(log, l1, l2);
    crate::ports::kad::surface::inputs::lemma_quiet_trans(log, l2, entry_log(id, log, i, mid, g, op, fin, man, now, step));
    let s3 = crate::ports::kad::table_log::with_bucket(s2, i, fin);
    crate::ports::kad::table_log::lemma_with_bucket(s2, i, fin);
    let nt = s3.table.dom();
    assert forall|b: nat| #[trigger] nt.contains(b) implies b < 256 by {
        if b != i { assert(s2.table.contains_key(b)); assert(s1.table.contains_key(b)); assert(s.table.contains_key(b)); }
    }
    assert(s3.table =~= table_of(nt, t1)) by {
        assert forall|b: nat| #[trigger] s3.table.contains_key(b) implies s3.table[b] == t1.bucket_view(b as int) by {
            assert(crate::protocol::Kademlia::routing::bkt(s3, b) == s3.table[b]);
            if b != i { lemma_bkt_table_of(s, touched, t0, b); }
        }
    }
    assert forall|b: nat| b < 256 && !nt.contains(b) implies #[trigger] t1.bucket_view(b as int)
        == crate::protocol::Kademlia::routing::empty_bucket() by {
        lemma_bkt_table_of(s, touched, t0, b);
        if b == i {
            assert(!s2.table.contains_key(i));
            assert(!s1.table.contains_key(i));
            assert(!s.table.contains_key(i));
        }
    }
}

/// The buckets of `kb` as a sequence, and their last `apply_pending` readings.
pub(crate) open spec fn bucket_views(kb: KBucketsTable<kbucket::Key<PeerId>, Addresses>) -> Seq<spec::Bucket> {
    Seq::new(256, |j: int| kb.bucket_view(j))
}
pub(crate) open spec fn bucket_gnows(kb: KBucketsTable<kbucket::Key<PeerId>, Addresses>) -> Seq<nat> {
    Seq::new(256, |j: int| kb.bucket_at(j).spec_gnow())
}

/// [port, K3] The log after each bucket of `t0` was maintained into `t1`'s at the reading `gs[j]`, and the touched buckets then.
pub(crate) open spec fn walk_log(id: spec::PeerId, log: Seq<gl::Entry>, t1: KBucketsTable<kbucket::Key<PeerId>, Addresses>,
    gs: Seq<nat>) -> Seq<gl::Entry>
{
    crate::ports::kad::table_log::buckets_log(id, log, bucket_views(t1), gs, 256)
}

/// [port, K3] Each bucket's maintenance, logged.
pub(crate) proof fn lemma_walk_log(c: spec::Config, id: spec::PeerId, log: Seq<gl::Entry>, touched: Set<nat>,
    t0: KBucketsTable<kbucket::Key<PeerId>, Addresses>, t1: KBucketsTable<kbucket::Key<PeerId>, Addresses>, gs: Seq<nat>)
    requires
        gl::log_inv(c, id, log), gl::fully_closed(log),
        gl::replay(id, log).table == table_of(touched, t0), touched_ok(touched, t0), gs.len() == 256,
        forall|j: int| 0 <= j < 256 ==> #[trigger] crate::ports::kad::table_log::maint(t0.bucket_view(j), t1.bucket_view(j), gs[j],
            c.bucket_size),
    ensures
        gl::log_inv(c, id, walk_log(id, log, t1, gs)), gl::fully_closed(walk_log(id, log, t1, gs)), gl::log_grows(log, walk_log(id, log, t1, gs)),
        gl::replay(id, walk_log(id, log, t1, gs))
            == (snode::Node { table: table_of(closest_touched(id, log, t1), t1), ..gl::replay(id, log) }),
        touched_ok(closest_touched(id, log, t1), t1),
        crate::ports::kad::surface::inputs::quiet(log, walk_log(id, log, t1, gs)), // [IOMatch-in] maintenance consumes no packet
{
    let s = gl::replay(id, log);
    let nbs = bucket_views(t1);
    assert forall|j: int| 0 <= j < 256 implies #[trigger] crate::ports::kad::table_log::maint(
        crate::protocol::Kademlia::routing::bkt(s, j as nat), nbs[j], gs[j], c.bucket_size) by {
        lemma_bkt_table_of(s, touched, t0, j as nat);
        assert(crate::ports::kad::table_log::maint(t0.bucket_view(j), t1.bucket_view(j), gs[j], c.bucket_size));
    }
    crate::ports::kad::table_log::lemma_buckets_log(c, id, log, nbs, gs, 256);
    crate::ports::kad::table_log::lemma_with_buckets(s, nbs, 256);
    let w = crate::ports::kad::table_log::with_buckets(s, nbs, 256);
    let nt = w.table.dom();
    assert forall|b: nat| #[trigger] nt.contains(b) implies b < 256 by {
        if !s.table.contains_key(b) { assert(b < 256); }
    }
    assert(w.table =~= table_of(nt, t1)) by {
        assert forall|b: nat| #[trigger] w.table.contains_key(b) implies w.table[b] == t1.bucket_view(b as int) by {
            assert(nt.contains(b));
            assert(crate::protocol::Kademlia::routing::bkt(w, b) == nbs[b as int]);
        }
    }
    assert forall|b: nat| b < 256 && !nt.contains(b) implies #[trigger] t1.bucket_view(b as int)
        == crate::protocol::Kademlia::routing::empty_bucket() by {
        lemma_bkt_table_of(s, touched, t0, b);
        assert(crate::protocol::Kademlia::routing::bkt(w, b) == nbs[b as int]);
    }
}

/// [port, K3] The log after the closest-keys iterator turned table `t0` into `t1`, and the touched buckets then.
pub(crate) open spec fn closest_log(id: spec::PeerId, log: Seq<gl::Entry>, t1: KBucketsTable<kbucket::Key<PeerId>, Addresses>)
    -> Seq<gl::Entry>
{
    crate::ports::kad::table_log::buckets_log(id, log, bucket_views(t1), bucket_gnows(t1), 256)
}
pub(crate) open spec fn closest_touched(id: spec::PeerId, log: Seq<gl::Entry>, t1: KBucketsTable<kbucket::Key<PeerId>, Addresses>)
    -> Set<nat>
{
    crate::ports::kad::table_log::with_buckets(gl::replay(id, log), bucket_views(t1), 256).table.dom()
}

/// [port, K3] What the closest-keys iterator did to the table, logged: one maintenance segment per changed bucket.
pub(crate) proof fn lemma_closest_log(c: spec::Config, id: spec::PeerId, log: Seq<gl::Entry>, touched: Set<nat>,
    t0: KBucketsTable<kbucket::Key<PeerId>, Addresses>, t1: KBucketsTable<kbucket::Key<PeerId>, Addresses>)
    requires
        gl::log_inv(c, id, log), gl::fully_closed(log),
        gl::replay(id, log).table == table_of(touched, t0), touched_ok(touched, t0),
        t0.table_wf(), t0.spec_bucket_size() == c.bucket_size,
        t1.spec_local_key() == t0.spec_local_key(), t1.spec_bucket_size() == t0.spec_bucket_size(),
        t1.num_buckets() == t0.num_buckets(),
        forall|j: int| 0 <= j < 256 ==> #[trigger] kbucket::bucket_maint(t0.bucket_at(j), t1.bucket_at(j)),
    ensures
        gl::log_inv(c, id, closest_log(id, log, t1)), gl::fully_closed(closest_log(id, log, t1)), gl::log_grows(log, closest_log(id, log, t1)),
        gl::replay(id, closest_log(id, log, t1))
            == (snode::Node { table: table_of(closest_touched(id, log, t1), t1), ..gl::replay(id, log) }),
        touched_ok(closest_touched(id, log, t1), t1),
        t1.table_wf(), t1.local_rank() == t0.local_rank(),
        crate::ports::kad::surface::inputs::quiet(log, closest_log(id, log, t1)), // [IOMatch-in] maintenance consumes no packet
{
    t0.lemma_table_maint(&t1);
    let gs = bucket_gnows(t1);
    assert forall|j: int| 0 <= j < 256 implies #[trigger] crate::ports::kad::table_log::maint(t0.bucket_view(j), t1.bucket_view(j),
        gs[j], c.bucket_size) by {
        assert(crate::ports::kad::table_log::maint(t0.bucket_view(j), t1.bucket_view(j), t1.bucket_at(j).spec_gnow(),
            t0.spec_bucket_size()));
    }
    lemma_walk_log(c, id, log, touched, t0, t1, gs);
}

impl<TStore> Behaviour<TStore> {
    /// [port, K2] The configured lifetimes can be added to a clock reading.
    pub closed spec fn wf(&self) -> bool {
        bounded_opt(self.record_ttl) && bounded_opt(self.provider_record_ttl)
    }
}
} // verus! [port, K2]

verus! { // [port, K2] 
/// The configurable strategies for the insertion of peers
/// and their addresses into the k-buckets of the Kademlia
/// routing table.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum BucketInserts {
    /// Whenever a connection to a peer is established as a
    /// result of a dialing attempt and that peer is not yet
    /// in the routing table, it is inserted as long as there
    /// is a free slot in the corresponding k-bucket. If the
    /// k-bucket is full but still has a free pending slot,
    /// it may be inserted into the routing table at a later time if an unresponsive
    /// disconnected peer is evicted from the bucket.
    OnConnected,
    /// New peers and addresses are only added to the routing table via
    /// explicit calls to [`Behaviour::add_address`].
    ///
    /// > **Note**: Even though peers can only get into the
    /// > routing table as a result of [`Behaviour::add_address`],
    /// > routing table entries are still updated as peers
    /// > connect and disconnect (i.e. the order of the entries
    /// > as well as the network addresses).
    Manual,
}
} // verus! [port, K2]

verus! { // [port, K2] 
/// The configurable filtering strategies for the acceptance of
/// incoming records.
///
/// This can be used for e.g. signature verification or validating
/// the accompanying [`Key`].
///
/// [`Key`]: crate::ports::kad::record::Key
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum StoreInserts {
    /// Whenever a (provider) record is received,
    /// the record is forwarded immediately to the [`RecordStore`].
    Unfiltered,
    /// Whenever a (provider) record is received, an event is emitted.
    /// Provider records generate a [`InboundRequest::AddProvider`] under
    /// [`Event::InboundRequest`], normal records generate a [`InboundRequest::PutRecord`]
    /// under [`Event::InboundRequest`].
    ///
    /// When deemed valid, a (provider) record needs to be explicitly stored in
    /// the [`RecordStore`] via [`RecordStore::put`] or [`RecordStore::add_provider`],
    /// whichever is applicable. A mutable reference to the [`RecordStore`] can
    /// be retrieved via [`Behaviour::store_mut`].
    FilterBoth,
}
} // verus! [port, K2]

verus! { // [port, K2]
/// The configuration for the `Kademlia` behaviour.
///
/// The configuration is consumed by [`Behaviour::new`].
// [fix, KAD-11, KAD-12, KAD-13, T9-derive] `#[derive(Debug, Clone)]` -> `Debug` derived, `Clone` written out below with
// its contract (the derived one would construct a `Config` the type invariant cannot follow)
#[derive(Debug)]
pub struct Config {
    kbucket_config: KBucketConfig,
    query_config: QueryConfig,
    protocol_config: ProtocolConfig,
    record_ttl: Option<Duration>,
    record_replication_interval: Option<Duration>,
    record_publication_interval: Option<Duration>,
    record_filtering: StoreInserts,
    provider_record_ttl: Option<Duration>,
    provider_publication_interval: Option<Duration>,
    kbucket_inserts: BucketInserts,
    caching: Caching,
    periodic_bootstrap_interval: Option<Duration>,
    automatic_bootstrap_throttle: Option<Duration>,
}

impl Clone for Config { // [fix, KAD-11, KAD-12, KAD-13, T9-derive] the derived clone, field by field
    #[verifier::external_body]
    fn clone(&self) -> (r: Self)
        ensures r == *self,
    {
        Config {
            kbucket_config: self.kbucket_config.clone(),
            query_config: self.query_config.clone(),
            protocol_config: self.protocol_config.clone(),
            record_ttl: self.record_ttl,
            record_replication_interval: self.record_replication_interval,
            record_publication_interval: self.record_publication_interval,
            record_filtering: self.record_filtering,
            provider_record_ttl: self.provider_record_ttl,
            provider_publication_interval: self.provider_publication_interval,
            kbucket_inserts: self.kbucket_inserts,
            caching: self.caching.clone(),
            periodic_bootstrap_interval: self.periodic_bootstrap_interval,
            automatic_bootstrap_throttle: self.automatic_bootstrap_throttle,
        }
    }
}

/// [port, K2] An interval that a periodic job can run on: positive and bounded.
pub open spec fn job_interval_ok(d: Option<Duration>) -> bool {
    match d { Some(x) => bounded_dur(x) && crate::ports::kad::shims::web_time::dur_ticks(x) > 0, None => true }
}

impl Config {
    /// [port, K3, KG16] The gate fixes the replication factor at `K_VALUE` (20): the closer-peers replies have
    /// `K_VALUE` entries whatever the configured factor, contrary to `find_closest_local_peers`' documentation
    /// (failure-log #13).
    pub closed spec fn kg16(&self) -> bool { self.query_config.replication_factor.get() == 20 }

    /// [port, K2] What `Behaviour::with_config` needs of its configuration. [fix, KAD-11, KAD-12, KAD-13] It is the
    /// configuration's invariant: the setters of its fields cap or drop a value the behaviour cannot use.
    pub closed spec fn wf(&self) -> bool {
        &&& self.kbucket_config.wf()
        &&& bounded_opt(self.record_ttl) && bounded_opt(self.provider_record_ttl)
        &&& job_interval_ok(self.record_replication_interval) && job_interval_ok(self.record_publication_interval)
        &&& job_interval_ok(self.provider_publication_interval)
        &&& bounded_opt(self.periodic_bootstrap_interval)
    }

    /// [fix, KAD-11, KAD-12, KAD-13] The invariant: `wf`. The setters below keep it; `Config::new`, outside `verus!`,
    /// starts from defaults that meet it (48 h TTLs, 1 h, 22 h and 12 h intervals, 5 min bootstrap, a 60 s pending
    /// timeout, 20 per bucket: trusted by inspection, KG10).
    #[verifier::type_invariant]
    spec fn config_inv(self) -> bool { self.wf() }

    /// [fix, KAD-13] `set_record_ttl`'s body: the TTL capped.
    fn set_record_ttl_k3(&mut self, record_ttl: Option<Duration>) {
        proof { use_type_invariant(&*self); }
        self.record_ttl = capped_opt_k3(record_ttl);
    }

    /// [fix, KAD-13] `set_provider_record_ttl`'s body: the TTL capped.
    fn set_provider_record_ttl_k3(&mut self, ttl: Option<Duration>) {
        proof { use_type_invariant(&*self); }
        self.provider_record_ttl = capped_opt_k3(ttl);
    }

    /// [fix, KAD-11] `set_replication_interval`'s body: a job interval.
    fn set_replication_interval_k3(&mut self, interval: Option<Duration>) {
        proof { use_type_invariant(&*self); }
        self.record_replication_interval = job_interval_k3(interval);
    }

    /// [fix, KAD-11] `set_publication_interval`'s body: a job interval.
    fn set_publication_interval_k3(&mut self, interval: Option<Duration>) {
        proof { use_type_invariant(&*self); }
        self.record_publication_interval = job_interval_k3(interval);
    }

    /// [fix, KAD-11] `set_provider_publication_interval`'s body: a job interval.
    fn set_provider_publication_interval_k3(&mut self, interval: Option<Duration>) {
        proof { use_type_invariant(&*self); }
        self.provider_publication_interval = job_interval_k3(interval);
    }

    /// [fix, KAD-11] `set_periodic_bootstrap_interval`'s body: the interval capped.
    fn set_periodic_bootstrap_interval_k3(&mut self, interval: Option<Duration>) {
        proof { use_type_invariant(&*self); }
        self.periodic_bootstrap_interval = capped_opt_k3(interval);
    }

    /// [fix, KAD-12] `set_kbucket_size`'s body (it keeps the invariant: a bucket holds at least one node).
    fn set_kbucket_size_k3(&mut self, size: NonZeroUsize) {
        proof { use_type_invariant(&*self); }
        self.kbucket_config.set_bucket_size(size);
    }

    /// [fix, KAD-12] `set_kbucket_pending_timeout`'s body: the timeout capped.
    fn set_kbucket_pending_timeout_k3(&mut self, timeout: Duration) {
        proof { use_type_invariant(&*self); }
        self.kbucket_config.set_pending_timeout(capped_k3(timeout));
    }
}

/// [fix, KAD-11, KAD-12, KAD-13] `d`, capped at `u32::MAX` seconds (about 136 years): any clock reading can take it
/// (`Instant + Duration` panics on overflow). Shorter durations are kept as they are.
fn capped_k3(d: Duration) -> (r: Duration)
    ensures bounded_dur(r), crate::ports::kad::shims::web_time::dur_secs(d) <= u32::MAX ==> r == d,
{
    proof { broadcast use crate::ports::kad::shims::web_time::axiom_max_dur_secs; }
    if d.as_secs() > u32::MAX as u64 { Duration::from_secs(u32::MAX as u64) } else { d }
}

/// [fix, KAD-13] An optional duration, capped (`capped_k3`).
fn capped_opt_k3(d: Option<Duration>) -> (r: Option<Duration>)
    ensures bounded_opt(r),
{
    match d { Some(d) => Some(capped_k3(d)), None => None }
}

/// [fix, KAD-11] A periodic job's interval: capped (`capped_k3`), and a zero interval disables the job, as `None` does
/// (a job cannot run every zero seconds: its `poll` asserts that the next run lies ahead).
fn job_interval_k3(i: Option<Duration>) -> (r: Option<Duration>)
    ensures job_interval_ok(r),
{
    match i {
        Some(d) => {
            let d = capped_k3(d);
            if d.is_zero() { None } else { Some(d) }
        }
        None => None,
    }
}
} // verus! [port, K2]

impl Default for Config {
    /// Returns the default configuration.
    ///
    /// Deprecated: use `Config::new` instead.
    fn default() -> Self {
        Self::new(protocol::DEFAULT_PROTO_NAME)
    }
}

verus! { // [port, K2] 
/// The configuration for Kademlia "write-back" caching after successful
/// lookups via [`Behaviour::get_record`].
#[derive(Debug, Clone)]
pub enum Caching {
    /// Caching is disabled and the peers closest to records being looked up
    /// that do not return a record are not tracked, i.e.
    /// [`GetRecordOk::FinishedWithNoAdditionalRecord`] is always empty.
    Disabled,
    /// Up to `max_peers` peers not returning a record that are closest to the key
    /// being looked up are tracked and returned in
    /// [`GetRecordOk::FinishedWithNoAdditionalRecord`]. The write-back operation must be
    /// performed explicitly, if desired and after choosing a record from the results, via
    /// [`Behaviour::put_record_to`].
    Enabled { max_peers: u16 },
}
} // verus! [port, K2]

impl Config {
    /// Builds a new `Config` with the given protocol name.
    pub fn new(protocol_name: StreamProtocol) -> Self {
        Config {
            kbucket_config: KBucketConfig::default(),
            query_config: QueryConfig::default(),
            protocol_config: ProtocolConfig::new(protocol_name),
            record_ttl: Some(Duration::from_secs(48 * 60 * 60)),
            record_replication_interval: Some(Duration::from_secs(60 * 60)),
            record_publication_interval: Some(Duration::from_secs(22 * 60 * 60)),
            record_filtering: StoreInserts::Unfiltered,
            provider_publication_interval: Some(Duration::from_secs(12 * 60 * 60)),
            provider_record_ttl: Some(Duration::from_secs(48 * 60 * 60)),
            kbucket_inserts: BucketInserts::OnConnected,
            caching: Caching::Enabled { max_peers: 1 },
            periodic_bootstrap_interval: Some(Duration::from_secs(5 * 60)),
            automatic_bootstrap_throttle: Some(bootstrap::DEFAULT_AUTOMATIC_THROTTLE),
        }
    }

    /// Sets the timeout for a single query.
    ///
    /// > **Note**: A single query usually comprises at least as many requests
    /// > as the replication factor, i.e. this is not a request timeout.
    ///
    /// The default is 60 seconds.
    pub fn set_query_timeout(&mut self, timeout: Duration) -> &mut Self {
        self.query_config.timeout = timeout;
        self
    }

    /// Sets the replication factor to use.
    ///
    /// The replication factor determines to how many closest peers
    /// a record is replicated. The default is [`crate::ports::kad::K_VALUE`].
    pub fn set_replication_factor(&mut self, replication_factor: NonZeroUsize) -> &mut Self {
        self.query_config.replication_factor = replication_factor;
        self
    }

    /// Sets the allowed level of parallelism for iterative queries.
    ///
    /// The `α` parameter in the Kademlia paper. The maximum number of peers
    /// that an iterative query is allowed to wait for in parallel while
    /// iterating towards the closest nodes to a target. Defaults to
    /// `ALPHA_VALUE`.
    ///
    /// This only controls the level of parallelism of an iterative query, not
    /// the level of parallelism of a query to a fixed set of peers.
    ///
    /// When used with [`Config::disjoint_query_paths`] it equals
    /// the amount of disjoint paths used.
    pub fn set_parallelism(&mut self, parallelism: NonZeroUsize) -> &mut Self {
        self.query_config.parallelism = parallelism;
        self
    }

    /// Require iterative queries to use disjoint paths for increased resiliency
    /// in the presence of potentially adversarial nodes.
    ///
    /// When enabled the number of disjoint paths used equals the configured
    /// parallelism.
    ///
    /// See the S/Kademlia paper for more information on the high level design
    /// as well as its security improvements.
    pub fn disjoint_query_paths(&mut self, enabled: bool) -> &mut Self {
        self.query_config.disjoint_query_paths = enabled;
        self
    }

    /// Sets the TTL for stored records.
    ///
    /// The TTL should be significantly longer than the (re-)publication
    /// interval, to avoid premature expiration of records. The default is 36
    /// hours.
    ///
    /// `None` means records never expire.
    ///
    /// Does not apply to provider records.
    pub fn set_record_ttl(&mut self, record_ttl: Option<Duration>) -> &mut Self {
        self.set_record_ttl_k3(record_ttl); // [fix, KAD-13] `self.record_ttl = record_ttl`, capped
        self
    }

    /// Sets whether or not records should be filtered before being stored.
    ///
    /// See [`StoreInserts`] for the different values.
    /// Defaults to [`StoreInserts::Unfiltered`].
    pub fn set_record_filtering(&mut self, filtering: StoreInserts) -> &mut Self {
        self.record_filtering = filtering;
        self
    }

    /// Sets the (re-)replication interval for stored records.
    ///
    /// Periodic replication of stored records ensures that the records
    /// are always replicated to the available nodes closest to the key in the
    /// context of DHT topology changes (i.e. nodes joining and leaving), thus
    /// ensuring persistence until the record expires. Replication does not
    /// prolong the regular lifetime of a record (for otherwise it would live
    /// forever regardless of the configured TTL). The expiry of a record
    /// is only extended through re-publication.
    ///
    /// This interval should be significantly shorter than the publication
    /// interval, to ensure persistence between re-publications. The default
    /// is 1 hour.
    ///
    /// `None` means that stored records are never re-replicated.
    ///
    /// Does not apply to provider records.
    pub fn set_replication_interval(&mut self, interval: Option<Duration>) -> &mut Self {
        self.set_replication_interval_k3(interval); // [fix, KAD-11] `self.record_replication_interval = interval`, checked
        self
    }

    /// Sets the (re-)publication interval of stored records.
    ///
    /// Records persist in the DHT until they expire. By default, published
    /// records are re-published in regular intervals for as long as the record
    /// exists in the local storage of the original publisher, thereby extending
    /// the records lifetime.
    ///
    /// This interval should be significantly shorter than the record TTL, to
    /// ensure records do not expire prematurely. The default is 24 hours.
    ///
    /// `None` means that stored records are never automatically re-published.
    ///
    /// Does not apply to provider records.
    pub fn set_publication_interval(&mut self, interval: Option<Duration>) -> &mut Self {
        self.set_publication_interval_k3(interval); // [fix, KAD-11] `self.record_publication_interval = interval`, checked
        self
    }

    /// Sets the TTL for provider records.
    ///
    /// `None` means that stored provider records never expire.
    ///
    /// Must be significantly larger than the provider publication interval.
    pub fn set_provider_record_ttl(&mut self, ttl: Option<Duration>) -> &mut Self {
        self.set_provider_record_ttl_k3(ttl); // [fix, KAD-13] `self.provider_record_ttl = ttl`, capped
        self
    }

    /// Sets the interval at which provider records for keys provided
    /// by the local node are re-published.
    ///
    /// `None` means that stored provider records are never automatically
    /// re-published.
    ///
    /// Must be significantly less than the provider record TTL.
    pub fn set_provider_publication_interval(&mut self, interval: Option<Duration>) -> &mut Self {
        self.set_provider_publication_interval_k3(interval); // [fix, KAD-11] `self.provider_publication_interval = interval`, checked
        self
    }

    /// Modifies the maximum allowed size of individual Kademlia packets.
    ///
    /// It might be necessary to increase this value if trying to put large
    /// records.
    pub fn set_max_packet_size(&mut self, size: usize) -> &mut Self {
        self.protocol_config.set_max_packet_size(size);
        self
    }

    /// Modifies the timeout duration of outbound substreams.
    ///
    /// * Default to `10` seconds.
    /// * May need to increase this value when sending large records with poor connection.
    pub fn set_substreams_timeout(&mut self, timeout: Duration) -> &mut Self {
        self.protocol_config.set_substreams_timeout(timeout);
        self
    }

    /// Sets the k-bucket insertion strategy for the Kademlia routing table.
    pub fn set_kbucket_inserts(&mut self, inserts: BucketInserts) -> &mut Self {
        self.kbucket_inserts = inserts;
        self
    }

    /// Sets the [`Caching`] strategy to use for successful lookups.
    ///
    /// The default is [`Caching::Enabled`] with a `max_peers` of 1.
    /// Hence, with default settings and a lookup quorum of 1, a successful lookup
    /// will result in the record being cached at the closest node to the key that
    /// did not return the record, i.e. the standard Kademlia behaviour.
    pub fn set_caching(&mut self, c: Caching) -> &mut Self {
        self.caching = c;
        self
    }

    /// Sets the interval on which [`Behaviour::bootstrap`] is called periodically.
    ///
    /// * Default to `5` minutes.
    /// * Set to `None` to disable periodic bootstrap.
    pub fn set_periodic_bootstrap_interval(&mut self, interval: Option<Duration>) -> &mut Self {
        self.set_periodic_bootstrap_interval_k3(interval); // [fix, KAD-11] `self.periodic_bootstrap_interval = interval`, capped
        self
    }

    /// Sets the configuration for the k-buckets.
    ///
    /// * Default to K_VALUE.
    ///
    /// **WARNING**: setting a `size` higher that `K_VALUE` may imply additional memory allocations.
    pub fn set_kbucket_size(&mut self, size: NonZeroUsize) -> &mut Self {
        self.set_kbucket_size_k3(size); // [fix, KAD-12] `self.kbucket_config.set_bucket_size(size)`, verified
        self
    }

    /// Sets the timeout duration after creation of a pending entry after which
    /// it becomes eligible for insertion into a full bucket, replacing the
    /// least-recently (dis)connected node.
    ///
    /// * Default to `60` s.
    pub fn set_kbucket_pending_timeout(&mut self, timeout: Duration) -> &mut Self {
        self.set_kbucket_pending_timeout_k3(timeout); // [fix, KAD-12] `self.kbucket_config.set_pending_timeout(timeout)`, capped
        self
    }

    /// Sets the time to wait before calling [`Behaviour::bootstrap`] after a new peer is inserted
    /// in the routing table. This prevent cascading bootstrap requests when multiple peers are
    /// inserted into the routing table "at the same time". This also allows to wait a little
    /// bit for other potential peers to be inserted into the routing table before triggering a
    /// bootstrap, giving more context to the future bootstrap request.
    ///
    /// * Default to `500` ms.
    /// * Set to `Some(Duration::ZERO)` to never wait before triggering a bootstrap request when a
    ///   new peer is inserted in the routing table.
    /// * Set to `None` to disable automatic bootstrap (no bootstrap request will be triggered when
    ///   a new peer is inserted in the routing table).
    #[cfg(test)]
    pub(crate) fn set_automatic_bootstrap_throttle(
        &mut self,
        duration: Option<Duration>,
    ) -> &mut Self {
        self.automatic_bootstrap_throttle = duration;
        self
    }
}

verus! { // [port, K2] the behaviour's methods (those not yet verified are external)
impl<TStore> Behaviour<TStore>
where
    TStore: RecordStore + Send + 'static,
{
    /// Creates a new `Kademlia` network behaviour with a default configuration.
    #[verifier::external] // [port, K2] not yet verified
    pub fn new(id: PeerId, store: TStore) -> Self {
        Self::with_config(id, store, Default::default())
    }

    /// Get the protocol name of this kademlia instance.
    #[verifier::external] // [port, K2] not yet verified
    pub fn protocol_names(&self) -> &[StreamProtocol] {
        self.protocol_config.protocol_names()
    }

    /// Creates a new `Kademlia` network behaviour with the given configuration.
    pub fn with_config(id: PeerId, store: TStore, config: Config) -> (r: Self)
        requires
            store.records_view() == Map::<spec::Key, Record>::empty(), // [port, K3] gate: a fresh store (KG11)
            store.providers_view() == Map::<(spec::Key, spec::PeerId), ProviderRecord>::empty(),
            store.owner_rank() == peer_rank(id), // [port, K3] the store is the local node's
            config.kg16(), // [port, K3] gate: the replication factor is `K_VALUE` (KG16, failure-log #13)
        ensures r.wf(), r.inv(),
            r.log_of() == Seq::<gl::Entry>::empty(), // [A20-8] a fresh node's log is empty (the run model's first boundary)
            r.sent_of() == Seq::<crate::ports::kad::surface::io::Out>::empty(), // [A24, KIO] and so are its records
            r.recvd_of() == Seq::<crate::ports::kad::surface::inputs::Input>::empty(),
    {
        proof { use_type_invariant(&config); } // [fix, KAD-11, KAD-12, KAD-13] `config.wf()`, the caller's obligation before
        let local_key = kbucket::Key::from(id);

        // [port, K2, T3] `.map(|interval| PutRecordJob::new(..))` -> a `match`
        let put_record_job = match config
            .record_replication_interval
            .or(config.record_publication_interval) {
            Some(interval) => Some(PutRecordJob::new(
                    id,
                    interval,
                    config.record_publication_interval,
                    config.record_ttl,
                )),
            None => None,
        };

        // [port, K2, T3] `.map(AddProviderJob::new)` (a function as a value) -> a `match`
        let add_provider_job = match config.provider_publication_interval {
            Some(interval) => Some(AddProviderJob::new(interval)),
            None => None,
        };

        // [A24, KIO] nothing handed out, nothing handed in yet
        let tracked gsent = crate::protocol::ghost_log_io::IoRec::<crate::ports::kad::surface::io::Out>::new();
        let tracked grecvd = crate::protocol::ghost_log_io::IoRec::<crate::ports::kad::surface::inputs::Input>::new();
        // [port, K3, I] the value is bound so that the proof below can follow it
        let mut r = Behaviour {
            store,
            caching: config.caching,
            kbuckets: KBucketsTable::new(local_key, config.kbucket_config),
            kbucket_inserts: config.kbucket_inserts,
            protocol_config: config.protocol_config,
            record_filtering: config.record_filtering,
            queued_events: VecDeque::with_capacity(config.query_config.replication_factor.get()),
            listen_addresses: Default::default(),
            queries: QueryPool::new(config.query_config),
            connected_peers: Default::default(),
            add_provider_job,
            put_record_job,
            record_ttl: config.record_ttl,
            provider_record_ttl: config.provider_record_ttl,
            external_addresses: Default::default(),
            local_peer_id: id,
            connections: Default::default(),
            mode: Mode::Client,
            auto_mode: true,
            no_events_waker: None,
            bootstrap_status: bootstrap::Status::new(
                config.periodic_bootstrap_interval,
                config.automatic_bootstrap_throttle,
            ),
            // [port, K3, I] the ghost state starts empty: the log replays to `init_node`
            glog: Tracked(crate::protocol::ghost_log_handle::GLog::new_from(snode::init_node(peer_rank(id)), model_config(config.query_config.replication_factor.get() as nat, config.kbucket_config.spec_bucket_size()))), // [A21] from the node's own initial state, bound to its configuration
            gcfg: Ghost(model_config(config.query_config.replication_factor.get() as nat, config.kbucket_config.spec_bucket_size())),
            gnow: Ghost(0),
            gtab: Ghost(arbitrary()),
            gsent: Tracked(gsent),
            grecvd: Tracked(grecvd),
        };
        r.gtab = Ghost(r.kbuckets); // [port, K3, I] the log starts at the initial table
        proof {
            lemma_live_refl(r.kbuckets);
            gl::lemma_empty_log(r.gcfg@, r.gid());
            crate::ports::kad::surface::inputs::lemma_recv_ok_empty(r.gid(), r.grecvd@@); // [IOMatch-in]
            crate::ports::kad::surface::io::lemma_tx_ok_empty(r.gid(), r.glog@@); // [A24, KIO]
            assert(r.node_view().store =~= Map::empty());
            assert(r.node_view().providers =~= Map::empty());
            assert(r.node_view().provided =~= Map::empty());
            assert(r.node_view().table =~= Map::empty());
            assert(table_of(r.gtouched(), r.gtab@) =~= Map::empty()); // [StateMatch] `tie_table`'s equation
            assert(r.node_view().queries =~= Map::empty());
            assert(r.node_view() == snode::init_node(r.gid()));
            crate::ports::kad::kbucket::axiom_asref_key(&local_key);
            kbucket::axiom_honest_key(local_key); // [port, K7-1]
            crate::ports::kad::surface::views::axiom_rank_of_peer_kb(id);
            reveal(table_inv);
            assert(table_inv(r.gtab@, r.gtouched(), r.gid(), r.gcfg@));
            reveal(query_inv);
            reveal(own_ok);
            reveal(announce_ok);
            reveal(puts_ok); // [port, K3-5]
            reveal(waits_ok); // [port, K3-4b]
            assert forall|m: spec::QueryId| !(#[trigger] r.queries.at(m) is Some) by { r.queries.lemma_at_none(m); }
            assert(query_inv(r.queries, r.gqueries_of(), r.gcfg@));
            reveal(boot_ok); // [port, K7-1] no query, none counted
            assert(boot_set(r.queries) =~= Set::<QueryId>::empty());
        }
        r
    }

    /// Gets an iterator over immutable references to all running queries.
    #[verifier::external] // [port, K2] not yet verified
    pub fn iter_queries(&self) -> impl Iterator<Item = QueryRef<'_>> {
        self.queries.iter().filter_map(|query| {
            if !query.is_finished() {
                Some(QueryRef { query })
            } else {
                None
            }
        })
    }

    /// Gets an iterator over mutable references to all running queries.
    #[verifier::external] // [port, K2] not yet verified
    pub fn iter_queries_mut(&mut self) -> impl Iterator<Item = QueryMut<'_>> {
        self.queries.iter_mut().filter_map(|query| {
            if !query.is_finished() {
                Some(QueryMut { query })
            } else {
                None
            }
        })
    }

    /// Gets an immutable reference to a running query, if it exists.
    #[verifier::external] // [port, K2] not yet verified
    pub fn query(&self, id: &QueryId) -> Option<QueryRef<'_>> {
        self.queries.get(id).and_then(|query| {
            if !query.is_finished() {
                Some(QueryRef { query })
            } else {
                None
            }
        })
    }

    /// Gets a mutable reference to a running query, if it exists.
    #[verifier::external] // [port, K2] not yet verified
    pub fn query_mut<'a>(&'a mut self, id: &QueryId) -> Option<QueryMut<'a>> {
        self.queries.get_mut(id).and_then(|query| {
            if !query.is_finished() {
                Some(QueryMut { query })
            } else {
                None
            }
        })
    }

    /// [port, K3, I] Logs the maintenance the live table is ahead of the logged one by (what the application's walks
    /// did), one segment per changed bucket; afterwards the logged table is the live one. Ghost state only.
    fn catch_up(&mut self)
        requires old(self).inv(),
        ensures
            self.inv(), self.gtab@ == self.kbuckets, gl::log_grows(old(self).log_of(), self.log_of()),
            crate::ports::kad::surface::inputs::quiet(old(self).log_of(), self.log_of()), // [8.6] no packet consumed
            *self == (Behaviour { glog: self.glog, gtab: self.gtab, ..*old(self) }),
            self.gpending() == old(self).gpending(),
            self.gissued() == old(self).gissued(),
            self.gnext_seq() == old(self).gnext_seq(),
            self.goutputs() == old(self).goutputs(),
            self.gmanual() == old(self).gmanual(),
            self.grec_of() == old(self).grec_of(), // [ghost-mirrors] no `Store` field in the segment
            self.gqueries_of() == old(self).gqueries_of(), // [ghost-mirrors] nor a `Queries` one
    {
        let ghost log0 = self.glog@@;
        let ghost t0 = self.gtab@;
        let ghost k = self.kbuckets;
        let ghost v0 = self.node_view();
        let ghost gs = Seq::new(256, |j: int| choose|g: nat|
            #[trigger] crate::ports::kad::table_log::maint(t0.bucket_view(j), k.bucket_view(j), g, t0.spec_bucket_size()));
        proof {
            reveal(table_inv);
            reveal(live_ok);
            assert forall|j: int| 0 <= j < 256 implies #[trigger] crate::ports::kad::table_log::maint(t0.bucket_view(j),
                k.bucket_view(j), gs[j], self.gcfg@.bucket_size) by {
                assert(k.bucket_view(j) == k.bucket_view(j));
            }
            lemma_walk_log(self.gcfg@, self.gid(), log0, self.gtouched(), t0, k, gs);
        }
        proof { let gl_to = walk_log(self.gid(), log0, k, gs); let gl_c = self.gcfg@; let gl_id = self.gid(); glog_to(self.glog.borrow_mut(), gl_c, gl_id, gl_to); } // [A21]
        self.gtab = Ghost(self.kbuckets);
        proof {
            reveal(table_inv);
            reveal(live_ok);
            lemma_live_refl(k);
            assert(table_inv(self.gtab@, self.gtouched(), self.gid(), self.gcfg@));
            assert(self.node_view() == (snode::Node { table: table_of(self.gtouched(), self.gtab@), ..v0 }));
        }
    }

    /// [port, K3, I] Logs a lookup through the entry API since the log replayed to `v0` over the table `t0` (the live
    /// one then): bucket `i`'s maintenance (it became `mid` at the reading `g`), then the entry's change as `step` (the
    /// bucket became `op`, the application's peers `man`), then the candidate's drop if the change also dropped it.
    /// Ghost state only; afterwards the logged table is the live one.
    fn log_lookup(&mut self, Ghost(log0): Ghost<Seq<gl::Entry>>, Ghost(t0): Ghost<KBucketsTable<kbucket::Key<PeerId>, Addresses>>,
        Ghost(v0): Ghost<snode::Node>, Ghost(i): Ghost<nat>, Ghost(mid): Ghost<spec::Bucket>, Ghost(g): Ghost<nat>,
        Ghost(op): Ghost<spec::Bucket>, Ghost(man): Ghost<Set<spec::PeerId>>, Ghost(step): Ghost<snode::Step>)
        requires
            old(self).log_of() == log0, // [H] the log the segments extend is the one at entry
            old(self).glog_bound(), // [A21] the log's handle is this node's
            queue_ok_seq(old(self).queued_events@, old(self).gid(), log0), // [outputs] the queue, certified at entry
            crate::ports::kad::surface::inputs::recv_ok(old(self).gid(), old(self).grecvd@@, log0), // [IOMatch-in] the inputs, at entry
            crate::ports::kad::surface::io::tx_ok(old(self).gid(), old(self).gsent@@, log0), // [A24, KIO] the send record, at entry
            // the invariant when the lookup started, caught up
            gl::log_inv(old(self).gcfg@, old(self).gid(), log0), gl::fully_closed(log0),
            gl::replay(old(self).gid(), log0) == v0, old(self).node_view() == v0, old(self).gtab@ == t0,
            v0.table == table_of(v0.table.dom(), t0), // [StateMatch] `tie_table`'s equation (the view reads the replay's table)
            table_inv(t0, old(self).gtouched(), old(self).gid(), old(self).gcfg@),
            query_inv(old(self).queries, old(self).gqueries_of(), old(self).gcfg@),
            old(self).wf(), old(self).kbuckets.spec_local_key().spec_preimage() == old(self).local_peer_id,
            kbucket::honest_key(old(self).kbuckets.spec_local_key()), // [port, K7-1]
            old(self).store.owner_rank() == old(self).gid(),
            own_ok(old(self).store.providers_view(), old(self).gid()),
            announce_ok(old(self).queries, old(self).local_peer_id),
            old(self).jobs_ok(),
            boot_ok(old(self).queries, old(self).bootstrap_status), // [port, K7-1]
            old(self).gcfg@.granularity == crate::ports::kad::surface::views::ticks_per_sec(),
            puts_ok(old(self).queries, old(self).gpending(), old(self).gissued()), // [port, K3-5]
            waits_ok(old(self).queries, old(self).gpending()), // [port, K3-4b]
            // the lookup and the entry's change
            i < 256,
            crate::ports::kad::table_log::maint(t0.bucket_view(i as int), mid, g, t0.spec_bucket_size()),
            old(self).kbuckets.bucket_at(i as int).wf(),
            kbucket::placed(old(self).kbuckets.bucket_view(i as int), old(self).gid(), i),
            old(self).kbuckets.bucket_at(i as int).cap() == t0.spec_bucket_size(),
            (old(self).kbuckets.bucket_at(i as int).wf()
                && kbucket::placed(old(self).kbuckets.bucket_view(i as int), t0.local_rank(), i)
                && old(self).kbuckets.bucket_at(i as int).cap() == t0.spec_bucket_size()) ==> old(self).kbuckets.table_wf(),
            old(self).kbuckets.local_rank() == t0.local_rank(),
            old(self).kbuckets.spec_bucket_size() == t0.spec_bucket_size(),
            old(self).kbuckets.spec_local_key() == t0.spec_local_key(),
            forall|j: int| 0 <= j < 256 && j != i ==> #[trigger] old(self).kbuckets.bucket_view(j) == t0.bucket_view(j),
            !(op == mid && man == v0.manual) ==> snode::node_step(old(self).gcfg@,
                old(self).gnow@, crate::ports::kad::table_log::with_bucket(v0, i, mid),
                snode::Node { manual: man, ..crate::protocol::Kademlia::routing::set_bkt(
                    crate::ports::kad::table_log::with_bucket(v0, i, mid), i, op) },
                None, Set::<spec::Packet>::empty(), step),
            // the change may also have dropped the candidate
            old(self).kbuckets.bucket_view(i as int) == op
                || old(self).kbuckets.bucket_view(i as int) == (spec::Bucket { pending: None, ..op }),
        ensures
            self.inv(), self.gtab@ == self.kbuckets, gl::log_grows(old(self).log_of(), self.log_of()),
            crate::ports::kad::surface::inputs::quiet(old(self).log_of(), self.log_of()), // [8.6] no packet consumed
            *self == (Behaviour { glog: self.glog, gtab: self.gtab, ..*old(self) }),
            self.gpending() == old(self).gpending(),
            self.gissued() == old(self).gissued(),
            self.gnext_seq() == old(self).gnext_seq(),
            self.goutputs() == old(self).goutputs(),
            self.gmanual() == man,
    {
        let ghost fin = self.kbuckets.bucket_view(i as int);
        proof {
            reveal(table_inv);
            lemma_entry_log(self.gcfg@, self.gid(), log0, self.gtouched(), t0, self.kbuckets, i, mid, g, op, fin, man, self.gnow@, step);
        }
        proof { let gl_to = entry_log(self.gid(), log0, i, mid, g, op, fin, man, self.gnow@, step); let gl_c = self.gcfg@; let gl_id = self.gid(); glog_to(self.glog.borrow_mut(), gl_c, gl_id, gl_to); } // [A21]
        self.gtab = Ghost(self.kbuckets);
        proof {
            reveal(table_inv);
            lemma_live_refl(self.kbuckets);
            assert(table_inv(self.gtab@, self.gtouched(), self.gid(), self.gcfg@));
            assert(self.node_view() == (snode::Node { table: table_of(self.gtouched(), self.gtab@), manual: man, ..v0 }));
        }
        proof { crate::ports::kad::surface::transport::lemma_queue_ok_grows(old(self).queued_events@, old(self).gid(), log0, self.glog@@); } // [outputs]
        proof { crate::ports::kad::surface::io::lemma_tx_ok_grows(old(self).gid(), old(self).gsent@@, log0, self.glog@@); } // [A24, KIO]
    }

    /// [port, K3, I] Logs what a walk over the buckets did since the log replayed to `v0` over the table `t0` (the live
    /// one then; each bucket applied its pending candidate at most): one maintenance segment per changed bucket. Ghost
    /// state only; afterwards the logged table is the live one.
    fn log_maint(&mut self, Ghost(log0): Ghost<Seq<gl::Entry>>, Ghost(t0): Ghost<KBucketsTable<kbucket::Key<PeerId>, Addresses>>,
        Ghost(v0): Ghost<snode::Node>)
        requires
            old(self).log_of() == log0, // [H] the log the segments extend is the one at entry
            old(self).glog_bound(), // [A21] the log's handle is this node's
            queue_ok_seq(old(self).queued_events@, old(self).gid(), log0), // [outputs] the queue, certified at entry
            crate::ports::kad::surface::inputs::recv_ok(old(self).gid(), old(self).grecvd@@, log0), // [IOMatch-in] the inputs, at entry
            crate::ports::kad::surface::io::tx_ok(old(self).gid(), old(self).gsent@@, log0), // [A24, KIO] the send record, at entry
            gl::log_inv(old(self).gcfg@, old(self).gid(), log0), gl::fully_closed(log0),
            gl::replay(old(self).gid(), log0) == v0, old(self).node_view() == v0, old(self).gtab@ == t0,
            v0.table == table_of(v0.table.dom(), t0), // [StateMatch] `tie_table`'s equation (the view reads the replay's table)
            table_inv(t0, old(self).gtouched(), old(self).gid(), old(self).gcfg@),
            query_inv(old(self).queries, old(self).gqueries_of(), old(self).gcfg@),
            old(self).wf(), old(self).kbuckets.spec_local_key().spec_preimage() == old(self).local_peer_id,
            kbucket::honest_key(old(self).kbuckets.spec_local_key()), // [port, K7-1]
            old(self).store.owner_rank() == old(self).gid(),
            own_ok(old(self).store.providers_view(), old(self).gid()),
            announce_ok(old(self).queries, old(self).local_peer_id),
            old(self).jobs_ok(),
            boot_ok(old(self).queries, old(self).bootstrap_status), // [port, K7-1]
            old(self).gcfg@.granularity == crate::ports::kad::surface::views::ticks_per_sec(),
            puts_ok(old(self).queries, old(self).gpending(), old(self).gissued()), // [port, K3-5]
            waits_ok(old(self).queries, old(self).gpending()), // [port, K3-4b]
            old(self).kbuckets.spec_local_key() == t0.spec_local_key(),
            old(self).kbuckets.spec_bucket_size() == t0.spec_bucket_size(),
            old(self).kbuckets.num_buckets() == t0.num_buckets(),
            forall|j: int| 0 <= j < 256 ==> #[trigger] kbucket::bucket_maint(t0.bucket_at(j), old(self).kbuckets.bucket_at(j)),
        ensures
            self.inv(), self.gtab@ == self.kbuckets, gl::log_grows(old(self).log_of(), self.log_of()),
            crate::ports::kad::surface::inputs::quiet(old(self).log_of(), self.log_of()), // [8.6] no packet consumed
            *self == (Behaviour { glog: self.glog, gtab: self.gtab, ..*old(self) }),
            self.gpending() == old(self).gpending(),
            self.gissued() == old(self).gissued(),
            self.gnext_seq() == old(self).gnext_seq(),
            self.goutputs() == old(self).goutputs(),
            self.gmanual() == old(self).gmanual(),
            self.grec_of() == old(self).grec_of(), // [ghost-mirrors] no `Store` field in the segment
    {
        proof {
            reveal(table_inv);
            lemma_closest_log(self.gcfg@, self.gid(), log0, self.gtouched(), t0, self.kbuckets);
        }
        proof { let gl_to = closest_log(self.gid(), log0, self.kbuckets); let gl_c = self.gcfg@; let gl_id = self.gid(); glog_to(self.glog.borrow_mut(), gl_c, gl_id, gl_to); } // [A21]
        self.gtab = Ghost(self.kbuckets);
        proof {
            reveal(table_inv);
            lemma_live_refl(self.kbuckets);
            assert(table_inv(self.gtab@, self.gtouched(), self.gid(), self.gcfg@));
            assert(self.node_view() == (snode::Node { table: table_of(self.gtouched(), self.gtab@), ..v0 }));
        }
        proof { crate::ports::kad::surface::transport::lemma_queue_ok_grows(old(self).queued_events@, old(self).gid(), log0, self.glog@@); } // [outputs]
        proof { crate::ports::kad::surface::io::lemma_tx_ok_grows(old(self).gid(), old(self).gsent@@, log0, self.glog@@); } // [A24, KIO]
    }

    /// [port, K3, I] Logs a query the behaviour has just started (`add_iter_closest`, `add_fixed`), since the log
    /// replayed to `v1` over the table `t0` and the pool `p0`: the maintenance the walk over the table did (none for
    /// `add_fixed`), `StartQuery { kind, required }`, and one `Seed` per peer the lookup starts from. Ghost state only;
    /// restores the invariant.
    #[verifier::spinoff_prover] // [port, K3] a separate solver: the proof is near the limit in the module's shared one
    fn log_new_query(&mut self, Ghost(log1): Ghost<Seq<gl::Entry>>, Ghost(t0): Ghost<KBucketsTable<kbucket::Key<PeerId>, Addresses>>,
        Ghost(v1): Ghost<snode::Node>, Ghost(p0): Ghost<QueryPool>, Ghost(r): Ghost<QueryId>, Ghost(kind): Ghost<spec::QueryKind>,
        Ghost(required): Ghost<nat>, Ghost(seeds): Ghost<Seq<spec::PeerId>>)
        requires
            old(self).log_of() == log1, // [H] the log the segments extend is the one at entry
            old(self).glog_bound(), // [A21] the log's handle is this node's
            queue_ok_seq(old(self).queued_events@, old(self).gid(), log1), // [outputs] the queue, certified at entry
            crate::ports::kad::surface::inputs::recv_ok(old(self).gid(), old(self).grecvd@@, log1), // [IOMatch-in] the inputs, at entry
            crate::ports::kad::surface::io::tx_ok(old(self).gid(), old(self).gsent@@, log1), // [A24, KIO] the send record, at entry
            // the invariant when the query started (caught up)
            gl::log_inv(old(self).gcfg@, old(self).gid(), log1), gl::fully_closed(log1),
            gl::replay(old(self).gid(), log1) == v1, old(self).gtab@ == t0,
            v1.table == table_of(v1.table.dom(), t0), // [StateMatch] `tie_table`'s equation (the view reads the replay's table)
            table_inv(t0, old(self).gtouched(), old(self).gid(), old(self).gcfg@),
            query_inv(p0, old(self).gqueries_of(), old(self).gcfg@),
            v1 == (snode::Node { queries: queries_view(p0, old(self).gqueries_of()), next_query: p0.spec_next_id(), ..old(self).node_view() }),
            old(self).wf(), old(self).kbuckets.spec_local_key().spec_preimage() == old(self).local_peer_id,
            kbucket::honest_key(old(self).kbuckets.spec_local_key()), // [port, K7-1]
            old(self).store.owner_rank() == old(self).gid(),
            own_ok(old(self).store.providers_view(), old(self).gid()),
            announce_ok(p0, old(self).local_peer_id),
            old(self).jobs_ok(),
            // [port, K7-1] a bootstrap is counted when it starts; another query leaves the count as it was
            if old(self).queries.pool()[r].spec_info() is Bootstrap { boot_ok(old(self).queries, old(self).bootstrap_status) }
                else { boot_ok(p0, old(self).bootstrap_status) },
            old(self).gcfg@.granularity == crate::ports::kad::surface::views::ticks_per_sec(),
            match old(self).queries.pool()[r].spec_info() { QueryInfo::AddProvider { key, .. } =>
                old(self).store.providers_view().contains_key((crate::ports::kad::surface::views::key_view(key), old(self).gid())), _ => true },
            // the walk over the table
            old(self).kbuckets.spec_local_key() == t0.spec_local_key(),
            old(self).kbuckets.spec_bucket_size() == t0.spec_bucket_size(),
            old(self).kbuckets.num_buckets() == t0.num_buckets(),
            forall|j: int| 0 <= j < 256 ==> #[trigger] kbucket::bucket_maint(t0.bucket_at(j), old(self).kbuckets.bucket_at(j)),
            // the new query, filed under the next identifier
            r.idx() == p0.spec_next_id(), old(self).queries.spec_next_id() == p0.spec_next_id() + 1,
            old(self).queries.wf(), old(self).queries.spec_config() == p0.spec_config(),
            old(self).queries.pool().dom() == p0.pool().dom().insert(r),
            forall|q: QueryId| q != r && #[trigger] p0.pool().contains_key(q) ==> old(self).queries.pool()[q] == p0.pool()[q],
            acks_of(old(self).queries.pool()[r].spec_info()) == Set::<spec::PeerId>::empty(),
            old(self).queries.pool()[r].looks_up() ==> (forall|x: spec::PeerId| #[trigger] old(self).queries.pool()[r].cands().contains_key(x)
                <==> seeds.contains(x)),
            old(self).queries.pool()[r].looks_up() ==> (forall|x: spec::PeerId| #[trigger] old(self).queries.pool()[r].cands().contains_key(x)
                ==> old(self).queries.pool()[r].cands()[x] == spec::Cand::NotContacted),
            !old(self).queries.pool()[r].looks_up() ==> seeds.len() == 0,
            // the new query agrees with its ghost record ([port, K7-2] split into its paths if it has disjoint ones)
            pq_ok(old(self).queries.pool()[r], start_of(crate::ports::kad::query_log::fresh_query(kind, required), old(self).queries.pool()[r])),
            fresh_paths(old(self).queries.pool()[r]),
            !old(self).queries.pool()[r].spec_finished(),
            old(self).queries.pool()[r].looks_up() || !(kind matches spec::QueryKind::Put { targets: None, .. }),
            old(self).queries.pool()[r].looks_up() && !(old(self).queries.pool()[r].spec_info() is GetClosestPeers)
                ==> old(self).queries.pool()[r].spec_num_results() == old(self).gcfg@.replication,
            !(old(self).queries.pool()[r].spec_info() matches QueryInfo::AddProvider { phase: AddProviderPhase::AddProvider { .. }, .. }),
            announced(old(self).queries.pool()[r].spec_info(), old(self).local_peer_id), // [port, K7-1]
            puts_ok(p0, old(self).gpending(), old(self).gissued()), // [port, K3-5]
            waits_ok(p0, old(self).gpending()), // [port, K3-4b]
            old(self).queries.pool()[r].looks_up() || old(self).queries.pool()[r].emitted() == Set::<PeerId>::empty(),
            // the start's guard
            match kind {
                spec::QueryKind::Put { record, targets } => spec::quorum_ok(old(self).gcfg@, targets, required)
                    && snode::query_record_source(v1, record),
                spec::QueryKind::FindNode { count, .. } => required == 0 && 1 <= count <= old(self).gcfg@.replication,
                _ => required == 0,
            },
            // the seeds: distinct peers of the walked table
            seeds.no_duplicates(),
            forall|i: int| 0 <= i < seeds.len() ==> old(self).kbuckets.holds(#[trigger] seeds[i]),
        ensures
            self.inv(), self.gtab@ == self.kbuckets, gl::log_grows(old(self).log_of(), self.log_of()),
            *self == (Behaviour { glog: self.glog, gtab: self.gtab, ..*old(self) }),
            // the new query, as the spec reads it; the rest of the node as when the query started
            self.node_view().queries.contains_key(r.idx()), self.node_view().queries[r.idx()].kind == kind,
            self.node_view().queries[r.idx()].active,
            self.node_view().store == v1.store, self.node_view().outputs == v1.outputs,
            self.node_view().providers == v1.providers,
    {
        proof {
            if !(old(self).queries.pool()[r].spec_info() is Bootstrap) { // [port, K7-1]
                lemma_boot_ok(p0, old(self).bootstrap_status, old(self).queries, old(self).bootstrap_status);
            }
        }
        let ghost id = self.gid();
        let ghost c = self.gcfg@;
        let ghost now = self.gnow@;
        proof {
            reveal(table_inv);
            lemma_closest_log(c, id, log1, self.gtouched(), t0, self.kbuckets);
            lemma_announce_frame(p0, self.queries, self.local_peer_id);
            // [port, K3-5] a new publication has issued nothing yet (requests belong to older queries)
            crate::protocol::Kademlia::node_inv::lemma_log_node_ok(c, id, log1);
            assert forall|seq: nat| #[trigger] self.gissued().contains_key(seq) implies self.gissued()[seq].query != r.idx() by {
                assert(v1.issued.contains_key(seq));
                assert(v1.queries.contains_key(v1.issued[seq].query));
            }
            lemma_puts_frame(p0, self.queries, self.gpending(), self.gpending(), self.gissued());
            // [port, K3-4b] the new query waits for no candidate yet
            assert(waits_q(self.queries.pool()[r], r.idx(), self.gpending()));
            lemma_waits(p0, self.queries, self.gpending(), self.gpending());
        }
        let ghost l2 = closest_log(id, log1, self.kbuckets);
        let ghost nt = closest_touched(id, log1, self.kbuckets);
        let ghost s2 = gl::replay(id, l2);
        proof { crate::ports::kad::query_log::lemma_start_log(c, id, l2, kind, required, now); }
        let ghost l3 = crate::ports::kad::query_log::start_log(id, l2, kind, required, now);
        let ghost q = s2.next_query;
        let ghost s3 = gl::replay(id, l3);
        // [port, K7-2, I] a lookup with disjoint paths splits (`Split`) before its seeds
        let ghost pq = self.queries.pool()[r];
        let ghost f = start_of(crate::ports::kad::query_log::fresh_query(kind, required), pq);
        proof {
            pq.lemma_cands_lookup();
            if pq.is_disjoint() { crate::ports::kad::query_log::lemma_split_log(c, id, l3, q, pq.npaths(), now); }
        }
        let ghost l3s = if pq.is_disjoint() { crate::ports::kad::query_log::split_log(id, l3, q, pq.npaths(), now) } else { l3 };
        let ghost s3s = gl::replay(id, l3s);
        proof {
            reveal(table_inv);
            assert(s3s.queries[q] == f && s3s.table == s3.table && s3s.id == s3.id);
            lemma_seeds_in_table(self.kbuckets, nt, s3s, seeds);
            crate::ports::kad::query_log::lemma_seeds_log(c, id, l3s, q, seeds, now);
        }
        proof { let gl_to = crate::ports::kad::query_log::seeds_log(id, l3s, q, seeds, now); let gl_c = self.gcfg@; let gl_id = self.gid(); glog_to(self.glog.borrow_mut(), gl_c, gl_id, gl_to); } // [A21]
        self.gtab = Ghost(self.kbuckets);
        let ghost mq = crate::ports::kad::query_log::seeded_all(f, seeds);
        // [ghost-mirrors] the replay's queries are the update (the segment's lemma)
        proof {
            lemma_live_refl(self.kbuckets);
            assert(table_inv(self.gtab@, self.gtouched(), self.gid(), self.gcfg@)) by { reveal(table_inv); }
            lemma_new_query_view(self.queries, p0, r, old(self).gqueries_of(), c, kind, required, seeds);
            let s4 = gl::replay(id, self.glog@@);
            assert(s2.queries == queries_view(p0, old(self).gqueries_of()));
            assert(s4.queries == s2.queries.insert(q, mq)) by {
                assert(s3s.queries.insert(q, mq) =~= s2.queries.insert(q, mq));
            }
            assert(s4.next_query == q + 1);
            assert(s4.table == table_of(nt, self.kbuckets));
            assert(self.node_view().queries == s4.queries);
            assert(self.node_view().table == s4.table);
            assert(self.node_view() == s4);
            crate::ports::kad::query_log::lemma_seeded_all(f, seeds, 0);
        }
        proof { crate::ports::kad::surface::transport::lemma_queue_ok_grows(old(self).queued_events@, old(self).gid(), log1, self.glog@@); } // [outputs]
        proof { crate::ports::kad::surface::io::lemma_tx_ok_grows(old(self).gid(), old(self).gsent@@, log1, self.glog@@); } // [A24, KIO]
    }

    /// [port, K7-1, I] Logs a bootstrap query filed again under its identifier for its next phase (`continue_iter_closest`),
    /// since the log replayed to `v1` over the table `t0` and the pool `p0` (which does not hold it; its ghost record has
    /// ended): the maintenance the walk over the table did, `Continue { key }`, and one `Seed` per peer the phase starts
    /// from. Ghost state only; restores the invariant.
    #[verifier::spinoff_prover] // [port, K7-1] a separate solver, as `log_new_query`
    fn log_continue(&mut self, Ghost(log1): Ghost<Seq<gl::Entry>>, Ghost(t0): Ghost<KBucketsTable<kbucket::Key<PeerId>, Addresses>>,
        Ghost(v1): Ghost<snode::Node>, Ghost(p0): Ghost<QueryPool>, Ghost(r): Ghost<QueryId>, Ghost(key): Ghost<spec::Key>,
        Ghost(seeds): Ghost<Seq<spec::PeerId>>)
        requires
            old(self).log_of() == log1, // [H] the log the segments extend is the one at entry
            old(self).glog_bound(), // [A21] the log's handle is this node's
            queue_ok_seq(old(self).queued_events@, old(self).gid(), log1), // [outputs] the queue, certified at entry
            crate::ports::kad::surface::inputs::recv_ok(old(self).gid(), old(self).grecvd@@, log1), // [IOMatch-in] the inputs, at entry
            crate::ports::kad::surface::io::tx_ok(old(self).gid(), old(self).gsent@@, log1), // [A24, KIO] the send record, at entry
            // the invariant when the phase ended (caught up), the query out of the pool
            gl::log_inv(old(self).gcfg@, old(self).gid(), log1), gl::fully_closed(log1),
            gl::replay(old(self).gid(), log1) == v1, old(self).gtab@ == t0,
            v1.table == table_of(v1.table.dom(), t0), // [StateMatch] `tie_table`'s equation (the view reads the replay's table)
            table_inv(t0, old(self).gtouched(), old(self).gid(), old(self).gcfg@),
            query_inv(p0, old(self).gqueries_of(), old(self).gcfg@),
            v1 == (snode::Node { queries: queries_view(p0, old(self).gqueries_of()), next_query: p0.spec_next_id(), ..old(self).node_view() }),
            old(self).wf(), old(self).kbuckets.spec_local_key().spec_preimage() == old(self).local_peer_id,
            kbucket::honest_key(old(self).kbuckets.spec_local_key()), // [port, K7-1]
            old(self).store.owner_rank() == old(self).gid(),
            own_ok(old(self).store.providers_view(), old(self).gid()),
            announce_ok(p0, old(self).local_peer_id),
            old(self).jobs_ok(),
            boot_ok(old(self).queries, old(self).bootstrap_status),
            old(self).gcfg@.granularity == crate::ports::kad::surface::views::ticks_per_sec(),
            puts_ok(p0, old(self).gpending(), old(self).gissued()),
            waits_ok(p0, old(self).gpending()),
            // the walk over the table
            old(self).kbuckets.spec_local_key() == t0.spec_local_key(),
            old(self).kbuckets.spec_bucket_size() == t0.spec_bucket_size(),
            old(self).kbuckets.num_buckets() == t0.num_buckets(),
            forall|j: int| 0 <= j < 256 ==> #[trigger] kbucket::bucket_maint(t0.bucket_at(j), old(self).kbuckets.bucket_at(j)),
            // the query, back under its identifier: its ghost record an ended node lookup that reported no result
            p0.at(r.idx()) is None, old(self).gqueries_of().contains_key(r.idx()), !old(self).gqueries_of()[r.idx()].active,
            old(self).gqueries_of()[r.idx()].kind is FindNode, !snode::reported(v1, r.idx()),
            old(self).queries.wf(), old(self).queries.spec_config() == p0.spec_config(),
            old(self).queries.spec_next_id() == p0.spec_next_id(),
            old(self).queries.pool().dom() == p0.pool().dom().insert(r),
            forall|q: QueryId| q != r && #[trigger] p0.pool().contains_key(q) ==> old(self).queries.pool()[q] == p0.pool()[q],
            old(self).queries.pool()[r].spec_info() is Bootstrap, old(self).queries.pool()[r].looks_up(),
            !old(self).queries.pool()[r].spec_finished(),
            announced(old(self).queries.pool()[r].spec_info(), old(self).local_peer_id),
            forall|x: spec::PeerId| #[trigger] old(self).queries.pool()[r].cands().contains_key(x) <==> seeds.contains(x),
            forall|x: spec::PeerId| #[trigger] old(self).queries.pool()[r].cands().contains_key(x)
                ==> old(self).queries.pool()[r].cands()[x] == spec::Cand::NotContacted,
            pq_ok(old(self).queries.pool()[r], start_of(crate::ports::kad::query_log::continued_query(old(self).gqueries_of()[r.idx()], key),
                old(self).queries.pool()[r])), // [port, K7-2] split into its paths if it has disjoint ones
            fresh_paths(old(self).queries.pool()[r]),
            old(self).queries.pool()[r].spec_num_results() == old(self).gcfg@.replication,
            // the seeds: distinct peers of the walked table
            seeds.no_duplicates(),
            forall|i: int| 0 <= i < seeds.len() ==> old(self).kbuckets.holds(#[trigger] seeds[i]),
        ensures
            self.inv(), self.gtab@ == self.kbuckets, gl::log_grows(old(self).log_of(), self.log_of()),
            *self == (Behaviour { glog: self.glog, gtab: self.gtab, ..*old(self) }),
    {
        let ghost id = self.gid();
        let ghost c = self.gcfg@;
        let ghost now = self.gnow@;
        let ghost m = r.idx();
        proof {
            reveal(table_inv);
            lemma_closest_log(c, id, log1, self.gtouched(), t0, self.kbuckets);
            lemma_announce_frame(p0, self.queries, self.local_peer_id);
            lemma_puts_frame(p0, self.queries, self.gpending(), self.gpending(), self.gissued());
            // the query waits for no candidate yet
            assert(waits_q(self.queries.pool()[r], m, self.gpending()));
            lemma_waits(p0, self.queries, self.gpending(), self.gpending());
        }
        let ghost l2 = closest_log(id, log1, self.kbuckets);
        let ghost nt = closest_touched(id, log1, self.kbuckets);
        let ghost s2 = gl::replay(id, l2);
        proof {
            assert(s2.queries == v1.queries && s2.outputs == v1.outputs);
            assert(snode::reported(s2, m) == snode::reported(v1, m));
            p0.lemma_at(r);
            assert(v1.queries[m] == old(self).gqueries_of()[m]);
            crate::ports::kad::query_log::lemma_continue_log(c, id, l2, m, key, now);
        }
        let ghost l3 = crate::ports::kad::query_log::continue_log(id, l2, m, key, now);
        let ghost s3 = gl::replay(id, l3);
        // [port, K7-2, I] a phase with disjoint paths splits (`Split`) before its seeds
        let ghost pq = self.queries.pool()[r];
        let ghost f0 = crate::ports::kad::query_log::continued_query(old(self).gqueries_of()[m], key);
        let ghost f = start_of(f0, pq);
        proof {
            pq.lemma_cands_lookup();
            assert(s3.queries[m] == f0);
            if pq.is_disjoint() { crate::ports::kad::query_log::lemma_split_log(c, id, l3, m, pq.npaths(), now); }
        }
        let ghost l3s = if pq.is_disjoint() { crate::ports::kad::query_log::split_log(id, l3, m, pq.npaths(), now) } else { l3 };
        let ghost s3s = gl::replay(id, l3s);
        proof {
            reveal(table_inv);
            assert(s3s.queries[m] == f && s3s.table == s3.table && s3s.id == s3.id);
            lemma_seeds_in_table(self.kbuckets, nt, s3s, seeds);
            crate::ports::kad::query_log::lemma_seeds_log(c, id, l3s, m, seeds, now);
        }
        proof { let gl_to = crate::ports::kad::query_log::seeds_log(id, l3s, m, seeds, now); let gl_c = self.gcfg@; let gl_id = self.gid(); glog_to(self.glog.borrow_mut(), gl_c, gl_id, gl_to); } // [A21]
        self.gtab = Ghost(self.kbuckets);
        let ghost mq = crate::ports::kad::query_log::seeded_all(f, seeds);
        // [ghost-mirrors] the replay's queries are the update (the segment's lemma)
        proof {
            lemma_live_refl(self.kbuckets);
            assert(table_inv(self.gtab@, self.gtouched(), self.gid(), self.gcfg@)) by { reveal(table_inv); }
            lemma_continue_view(self.queries, p0, r, old(self).gqueries_of(), c, key, seeds);
            let s4 = gl::replay(id, self.glog@@);
            assert(s2.queries == queries_view(p0, old(self).gqueries_of()));
            assert(s4.queries == s2.queries.insert(m, mq)) by {
                assert(s3s.queries.insert(m, mq) =~= s2.queries.insert(m, mq));
            }
            assert(s4.table == table_of(nt, self.kbuckets));
            assert(self.node_view().queries == s4.queries);
            assert(self.node_view().table == s4.table);
            assert(self.node_view() == s4);
        }
        proof { crate::ports::kad::surface::transport::lemma_queue_ok_grows(old(self).queued_events@, old(self).gid(), log1, self.glog@@); } // [outputs]
        proof { crate::ports::kad::surface::io::lemma_tx_ok_grows(old(self).gid(), old(self).gsent@@, log1, self.glog@@); } // [A24, KIO]
    }

    /// [port, K3, I] Logs what `QueryPool::poll` did when it reported nothing (`Waiting(None)`, `Idle`) since the state
    /// `b0`: each candidate it timed out, a `Timeout`. Ghost state only; restores the invariant.
    fn log_advanced(&mut self, Ghost(b0): Ghost<Self>)
        requires
            b0.inv(),
            *old(self) == (Behaviour { queries: old(self).queries, ..b0 }),
            old(self).queries.wf(), old(self).queries.spec_config() == b0.queries.spec_config(),
            old(self).queries.spec_next_id() == b0.queries.spec_next_id(),
            old(self).queries.pool().dom() == b0.queries.pool().dom(),
            forall|id: QueryId| #[trigger] b0.queries.pool().contains_key(id)
                ==> crate::ports::kad::query::advanced(b0.queries.pool()[id], old(self).queries.pool()[id]),
        ensures
            self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            *self == (Behaviour { glog: self.glog, ..*old(self) }),
    {
        proof { lemma_boot_ok(b0.queries, b0.bootstrap_status, old(self).queries, old(self).bootstrap_status); } // [port, K7-1]
        let ghost id = b0.gid();
        let ghost c = b0.gcfg@;
        let ghost log0 = b0.glog@@;
        let ghost meta0 = self.gqueries_of(); // [ghost-mirrors] the records before the log grows
        let ghost q2 = queries_view(self.queries, meta0);
        proof {
            lemma_pool_advanced(b0.queries, self.queries, self.gqueries_of(), c);
            lemma_announce_frame(b0.queries, self.queries, self.local_peer_id);
            lemma_puts_frame(b0.queries, self.queries, self.gpending(), self.gpending(), self.gissued()); // [port, K3-5]
            assert forall|q: QueryId| #[trigger] self.queries.pool().contains_key(q) implies b0.queries.pool().contains_key(q)
                && shrinks(b0.queries.pool()[q], self.queries.pool()[q]) by {
                lemma_shrinks_advanced(b0.queries.pool()[q], self.queries.pool()[q]);
            }
            lemma_waits(b0.queries, self.queries, self.gpending(), self.gpending()); // [port, K3-4b]
            let l = crate::ports::kad::query_log::lemma_timeouts(c, id, log0, q2, self.gnow@); // [H] the concrete extension
            let gl_c = self.gcfg@; let gl_id = self.gid(); glog_to(self.glog.borrow_mut(), gl_c, gl_id, l); // [A21]
            lemma_gqueries_norm(*self, meta0); // [ghost-mirrors] the replay's queries are the new pool's reading
        }
    }

    /// [port, K3, I] Logs what `QueryPool::poll` did when it removed query `q` (`Finished`, `Timeout`) since the state
    /// `b0`: each candidate it timed out, a `Timeout`; `q`'s view is frozen in its ghost record, its end to be logged
    /// by `query_finished` / `query_timeout`. Ghost state only; restores the invariant.
    #[verifier::spinoff_prover] // [port, K3] a separate solver
    fn log_removed(&mut self, Ghost(b0): Ghost<Self>, Ghost(q): Ghost<Query>)
        requires
            b0.inv(),
            *old(self) == (Behaviour { queries: old(self).queries, ..b0 }),
            old(self).queries.wf(), old(self).queries.spec_config() == b0.queries.spec_config(),
            old(self).queries.spec_next_id() == b0.queries.spec_next_id(),
            b0.queries.pool().contains_key(q.spec_id()),
            old(self).queries.pool().dom() == b0.queries.pool().dom().remove(q.spec_id()),
            forall|id: QueryId| #[trigger] old(self).queries.pool().contains_key(id)
                ==> crate::ports::kad::query::advanced(b0.queries.pool()[id], old(self).queries.pool()[id]),
            crate::ports::kad::query::stepped(b0.queries.pool()[q.spec_id()], q),
            q.spec_finished() || crate::ports::kad::query::advanced(b0.queries.pool()[q.spec_id()], q),
        ensures
            self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            *self == (Behaviour { glog: self.glog, ..*old(self) }),
            self.gqueries_of().contains_key(q.spec_id().idx()), self.queries.at(q.spec_id().idx()) is None,
            pq_ok(q, self.gqueries_of()[q.spec_id().idx()]),
            query_view(q, self.gqueries_of()[q.spec_id().idx()]) == self.gqueries_of()[q.spec_id().idx()],
            q.looks_up() && !(q.spec_info() is GetClosestPeers) ==> q.spec_num_results() == self.gcfg@.replication,
            q.spec_info() is GetClosestPeers ==> !b0.queries.pool()[q.spec_id()].spec_finished(),
            // [port, K7-1] a bootstrap query handed back is still counted; its first phase looked up the node itself
            q.spec_info() is Bootstrap ==> boot_room(self.queries, self.bootstrap_status),
            announced(q.spec_info(), self.local_peer_id),
    {
        proof {
            lemma_boot_ok(b0.queries, b0.bootstrap_status, old(self).queries, old(self).bootstrap_status); // [port, K7-1]
            if q.spec_info() is Bootstrap {
                lemma_boot_room(b0.queries, b0.bootstrap_status, old(self).queries, old(self).bootstrap_status, q.spec_id());
            }
            reveal(announce_ok);
            assert(announced(b0.queries.pool()[q.spec_id()].spec_info(), b0.local_peer_id));
        }
        let ghost id = b0.gid();
        let ghost c = b0.gcfg@;
        let ghost log0 = b0.glog@@;
        let ghost m = q.spec_id().idx();
        let ghost meta2 = self.gqueries_of().insert(m, query_view(q, self.gqueries_of()[m]));
        let ghost q2 = queries_view(self.queries, meta2);
        proof {
            lemma_pool_removed(b0.queries, self.queries, q, self.gqueries_of(), c);
            lemma_puts_frame(b0.queries, self.queries, self.gpending(), self.gpending(), self.gissued()); // [port, K3-5]
            assert forall|q2: QueryId| #[trigger] self.queries.pool().contains_key(q2) implies b0.queries.pool().contains_key(q2)
                && shrinks(b0.queries.pool()[q2], self.queries.pool()[q2]) by {
                lemma_shrinks_advanced(b0.queries.pool()[q2], self.queries.pool()[q2]);
            }
            lemma_waits(b0.queries, self.queries, self.gpending(), self.gpending()); // [port, K3-4b]
            lemma_announce_frame(b0.queries, self.queries, self.local_peer_id);
            assert(b0.queries.pool().contains_key(q.spec_id()));
            let l = crate::ports::kad::query_log::lemma_timeouts(c, id, log0, q2, self.gnow@); // [H] the concrete extension
            let gl_c = self.gcfg@; let gl_id = self.gid(); glog_to(self.glog.borrow_mut(), gl_c, gl_id, l); // [A21]
            lemma_gqueries_norm(*self, meta2); // [ghost-mirrors] the replay's queries are the new pool's reading of meta2
        }
    }

    /// [port, K3, I] Logs what `QueryPool::poll` did when it handed out query `qid` (reading `qv`) to contact `peer`, since
    /// the state `b0` (at the poll's reading `now`): each candidate it timed out, a `Timeout`; then the request `ev`
    /// the behaviour hands to the handler: `SendRequest` (a lookup's or a publication's request), or `SendAddProvider`
    /// (a provider publication's announcement, D3). Ghost state only; restores the invariant.
    #[verifier::spinoff_prover] // [port, K3] a separate solver
    fn log_sent(&mut self, Ghost(b0): Ghost<Self>, Ghost(qid): Ghost<QueryId>, Ghost(qv): Ghost<Query>, Ghost(peer): Ghost<PeerId>,
        Ghost(ev): Ghost<HandlerIn>, Ghost(now): Ghost<Instant>, Ghost(sends): Ghost<bool>)
        requires
            // [fix, KAD-15] `sends`: the announcement is sent only while the node provides the key (its own provider
            // record is stored, checked at the send); otherwise nothing is sent
            !sends ==> (qv.spec_info() matches QueryInfo::AddProvider { phase: AddProviderPhase::AddProvider { .. }, .. }),
            sends ==> match qv.spec_info() { QueryInfo::AddProvider { key, phase: AddProviderPhase::AddProvider { .. }, .. } =>
                b0.store.providers_view().contains_key((crate::ports::kad::surface::views::key_view(key), b0.gid())), _ => true },
            b0.inv(), b0.gnow@ == crate::ports::kad::surface::views::time_of(now),
            *old(self) == (Behaviour { queries: old(self).queries, queued_events: old(self).queued_events, ..b0 }),
            // [outputs] the queue is b0's, possibly with one event after it: the request `ev` to `peer` (sent, the peer
            // connected) or a dial; the request is certified by this call's record
            b0.queued_events@.len() <= old(self).queued_events@.len() <= b0.queued_events@.len() + 1,
            forall|i: int| 0 <= i < b0.queued_events@.len() ==> #[trigger] old(self).queued_events@[i] == b0.queued_events@[i],
            old(self).queued_events@.len() > b0.queued_events@.len() ==>
                (old(self).queued_events@.last() matches ToSwarm::NotifyHandler { peer_id, event, .. } ==> sends && peer_id == peer && event == ev)
                && !(old(self).queued_events@.last() is GenerateEvent), // [K3-10] a request, not an event for the application
            old(self).queries.wf(), old(self).queries.spec_config() == b0.queries.spec_config(),
            old(self).queries.spec_next_id() == b0.queries.spec_next_id(),
            old(self).queries.pool().dom() == b0.queries.pool().dom(), b0.queries.pool().contains_key(qid),
            forall|id: QueryId| #[trigger] b0.queries.pool().contains_key(id) && id != qid
                ==> crate::ports::kad::query::advanced(b0.queries.pool()[id], old(self).queries.pool()[id]),
            crate::ports::kad::query::contacted(b0.queries.pool()[qid], qv, peer),
            old(self).queries.pool()[qid].wf(), old(self).queries.pool()[qid].keeps(&qv),
            old(self).queries.pool()[qid].cands() == qv.cands(), old(self).queries.pool()[qid].same_paths(&qv), // [port, K7-2]
            old(self).queries.pool()[qid].spec_finished() == qv.spec_finished()
                || (qv.spec_info() matches QueryInfo::AddProvider { phase: AddProviderPhase::AddProvider { .. }, .. }),
            request_of(qv.spec_info(), qid, ev),
            old(self).queries.pool()[qid].emitted() == qv.emitted(), // [port, K3-5]
        ensures
            self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            *self == (Behaviour { glog: self.glog, ..*old(self) }),
            sends ==> crate::ports::kad::surface::transport::sent_ok(self.gid(), self.glog@@, peer, ev), // [outputs] the request is recorded
            sends ==> crate::ports::kad::surface::io::sent_new(self.gid(), old(self).glog@@, self.glog@@, peer, ev), // [A24, KIO] by this step's own `Send`
    {
        proof { lemma_boot_ok(b0.queries, b0.bootstrap_status, old(self).queries, old(self).bootstrap_status); } // [port, K7-1]
        let ghost r = Self::lemma_sent(b0, self.queries, qid, qv, peer, ev, now, sends);
        proof { let gl_to = r.0; let gl_c = self.gcfg@; let gl_id = self.gid(); glog_to(self.glog.borrow_mut(), gl_c, gl_id, gl_to); } // [A21]
        proof { lemma_gqueries_norm(*self, b0.gqueries_of()); } // [ghost-mirrors] the replay's queries: the new pool's reading
        proof { // [port, K3-5]
            let v0 = b0.node_view();
            crate::protocol::Kademlia::node_inv::lemma_log_node_ok(b0.gcfg@, b0.gid(), b0.glog@@);
            lemma_puts_sent(b0.queries, self.queries, qid, qv, peer, v0.pending, v0.issued, v0.next_seq, r.1, r.2,
                b0.gqueries_of(), b0.gcfg@);
            lemma_waits_sent(b0.queries, self.queries, qid, qv, peer, v0.pending, v0.issued, v0.next_seq, r.1, r.2); // [port, K3-4b]
        }
        proof { lemma_queue_extend(b0.queued_events@, self.queued_events@, self.gid(), b0.glog@@, self.glog@@); } // [outputs]
    }

    /// [port, K3] What `log_sent` logs: the timeouts, then `SendRequest` or `SendAddProvider`; the log, and the pending
    /// and issued requests and the next request number it leaves.
    /// [port, K3] The timeouts `QueryPool::poll` caused before it handed out query `qid` to contact `peer`, logged: the log
    /// it leaves, and what the send needs of it.
    #[verifier::spinoff_prover] // [port, K3] a separate solver
    proof fn lemma_contact_log(b0: Self, p1: QueryPool, qid: QueryId, qv: Query, peer: PeerId, ev: HandlerIn, now: Instant)
        -> (l1: Seq<gl::Entry>)
        requires
            b0.inv(), b0.gnow@ == crate::ports::kad::surface::views::time_of(now),
            p1.wf(), p1.spec_config() == b0.queries.spec_config(),
            p1.spec_next_id() == b0.queries.spec_next_id(),
            p1.pool().dom() == b0.queries.pool().dom(), b0.queries.pool().contains_key(qid),
            forall|id: QueryId| #[trigger] b0.queries.pool().contains_key(id) && id != qid
                ==> crate::ports::kad::query::advanced(b0.queries.pool()[id], p1.pool()[id]),
            crate::ports::kad::query::contacted(b0.queries.pool()[qid], qv, peer),
            p1.pool()[qid].wf(), p1.pool()[qid].keeps(&qv),
            p1.pool()[qid].cands() == qv.cands(), p1.pool()[qid].same_paths(&qv), // [port, K7-2]
            p1.pool()[qid].spec_finished() == qv.spec_finished()
                || (qv.spec_info() matches QueryInfo::AddProvider { phase: AddProviderPhase::AddProvider { .. }, .. }),
            request_of(qv.spec_info(), qid, ev),
        ensures ({
            let m = qid.idx();
            let v1 = queries_view(p1, b0.gqueries_of());
            let q2 = before_contact(v1, m, peer_rank(peer), qv.looks_up());
            let s1 = gl::replay(b0.gid(), l1);
            &&& query_inv(p1, b0.gqueries_of(), b0.gcfg@) && announce_ok(p1, b0.local_peer_id)
            &&& gl::log_inv(b0.gcfg@, b0.gid(), l1) && gl::fully_closed(l1) && gl::log_grows(b0.glog@@, l1)
            &&& crate::ports::kad::surface::inputs::quiet(b0.glog@@, l1) // [IOMatch-in]
            &&& s1 == (snode::Node { queries: q2, ..b0.node_view() })
            &&& s1.id == b0.gid() && b0.gid() == peer_rank(b0.local_peer_id)
            &&& b0.gcfg@.granularity == crate::ports::kad::surface::views::ticks_per_sec()
            &&& s1.queries.contains_key(m) && s1.queries[m].kind == b0.gqueries_of()[m].kind
            &&& s1.queries[m].active == b0.gqueries_of()[m].active && s1.queries[m].step == b0.gqueries_of()[m].step
            &&& pq_ok(qv, b0.gqueries_of()[m])
            &&& qv.looks_up() ==> s1.queries[m].cands.contains_key(peer_rank(peer))
                    && s1.queries[m].cands[peer_rank(peer)] == spec::Cand::NotContacted
                    && v1 == q2.insert(m, sent_view(q2[m], peer_rank(peer), qv.owner()[peer_rank(peer)]))
            &&& qv.looks_up() ==> crate::protocol::Kademlia::lookup_defs::is_disjoint(s1.queries[m]) == qv.is_disjoint() // [port, K7-2]
            &&& qv.is_disjoint() ==> path_send_ok(s1.queries[m], qv.owner()[peer_rank(peer)], peer_rank(peer))
            &&& !qv.looks_up() ==> qv.members().contains(peer) && s1.queries[m].cands == b0.gqueries_of()[m].cands
                    && s1.queries[m].paths == b0.gqueries_of()[m].paths
                    && b0.queries.pool()[qid].members() == qv.members()
                    && publishes_among_closest(b0.queries.pool()[qid], b0.gqueries_of()[m], b0.gcfg@)
                    && !b0.queries.pool()[qid].looks_up() && v1 == q2
            &&& match qv.spec_info() { QueryInfo::AddProvider { phase: AddProviderPhase::AddProvider { provider_id, .. }, .. } =>
                    provider_id == b0.local_peer_id, _ => true }
            &&& s1.provided == b0.node_view().provided // [fix, KAD-15]
        }),
    {
        broadcast use crate::ports::kad::surface::inputs::group_quiet; // [IOMatch-in] what follows logs no packet consumed
        let id = b0.gid();
        let c = b0.gcfg@;
        let m = qid.idx();
        let meta = b0.gqueries_of();
        let v1 = queries_view(p1, meta);
        let q2 = before_contact(v1, m, peer_rank(peer), qv.looks_up());
        lemma_pool_contacted(b0.queries, p1, qid, qv, peer, meta, c);
        lemma_announce_frame(b0.queries, p1, b0.local_peer_id);
        let lt = crate::ports::kad::query_log::lemma_timeouts(c, id, b0.glog@@, q2, b0.gnow@); // [H] the concrete extension
        lemma_query_cfg(b0.queries, meta, c);
        b0.queries.lemma_wf_ids();
        reveal(announce_ok);
        lt
    }

    #[verifier::spinoff_prover] // [port, K3] a separate solver
    proof fn lemma_sent(b0: Self, p1: QueryPool, qid: QueryId, qv: Query, peer: PeerId, ev: HandlerIn, now: Instant, sends: bool)
        -> (r: (Seq<gl::Entry>, Map<nat, spec::Request>, Map<nat, spec::Request>, nat))
        requires
            // [fix, KAD-15] `sends`: the announcement is sent only while the node provides the key (its own provider
            // record is stored, checked at the send); otherwise nothing is sent
            !sends ==> (qv.spec_info() matches QueryInfo::AddProvider { phase: AddProviderPhase::AddProvider { .. }, .. }),
            sends ==> match qv.spec_info() { QueryInfo::AddProvider { key, phase: AddProviderPhase::AddProvider { .. }, .. } =>
                b0.store.providers_view().contains_key((crate::ports::kad::surface::views::key_view(key), b0.gid())), _ => true },
            b0.inv(), b0.gnow@ == crate::ports::kad::surface::views::time_of(now),
            p1.wf(), p1.spec_config() == b0.queries.spec_config(),
            p1.spec_next_id() == b0.queries.spec_next_id(),
            p1.pool().dom() == b0.queries.pool().dom(), b0.queries.pool().contains_key(qid),
            forall|id: QueryId| #[trigger] b0.queries.pool().contains_key(id) && id != qid
                ==> crate::ports::kad::query::advanced(b0.queries.pool()[id], p1.pool()[id]),
            crate::ports::kad::query::contacted(b0.queries.pool()[qid], qv, peer),
            p1.pool()[qid].wf(), p1.pool()[qid].keeps(&qv),
            p1.pool()[qid].cands() == qv.cands(), p1.pool()[qid].same_paths(&qv), // [port, K7-2]
            p1.pool()[qid].spec_finished() == qv.spec_finished()
                || (qv.spec_info() matches QueryInfo::AddProvider { phase: AddProviderPhase::AddProvider { .. }, .. }),
            request_of(qv.spec_info(), qid, ev),
        ensures
            query_inv(p1, b0.gqueries_of(), b0.gcfg@), announce_ok(p1, b0.local_peer_id),
            gl::log_inv(b0.gcfg@, b0.gid(), r.0), gl::fully_closed(r.0), gl::log_grows(b0.glog@@, r.0),
            crate::ports::kad::surface::inputs::quiet(b0.glog@@, r.0), // [IOMatch-in]
            gl::replay(b0.gid(), r.0) == (snode::Node { queries: queries_view(p1, b0.gqueries_of()), pending: r.1, issued: r.2,
                next_seq: r.3, ..b0.node_view() }),
            sent_one(b0.node_view().pending, b0.node_view().issued, b0.node_view().next_seq, r.1, r.2, peer_rank(peer),
                qid.idx(), qv.looks_up()), // [port, K3-5]
            sends ==> crate::ports::kad::surface::transport::sent_ok(b0.gid(), r.0, peer, ev), // [outputs]
            sends ==> crate::ports::kad::surface::io::sent_new(b0.gid(), b0.glog@@, r.0, peer, ev), // [A24, KIO] by this step's own `Send`
    {
        broadcast use crate::ports::kad::surface::inputs::group_quiet; // [IOMatch-in] what follows logs no packet consumed
        let id = b0.gid();
        let m = qid.idx();
        let l1 = Self::lemma_contact_log(b0, p1, qid, qv, peer, ev, now);
        if sends {
            if let QueryInfo::AddProvider { key, phase: AddProviderPhase::AddProvider { .. }, .. } = qv.spec_info() {
                b0.lemma_provides(crate::ports::kad::surface::views::key_view(key)); // [fix, KAD-15]
            }
            let r = lemma_send_step(b0.gcfg@, id, l1, b0.gnow@, m, peer, qv, b0.gqueries_of()[m], qid, ev, now, b0.queries.pool()[qid],
                b0.local_peer_id, qv.owner()[peer_rank(peer)]);
            crate::ports::kad::surface::io::lemma_sent_new_from(id, b0.glog@@, l1, r.0, peer, ev); // [A24, KIO]
            r
        } else {
            // [fix, KAD-15] an announcement the node no longer backs is not sent: the timeouts only
            qv.lemma_cands_lookup();
            (l1, b0.node_view().pending, b0.node_view().issued, b0.node_view().next_seq)
        }
    }

    /// [port, K3, I] Logs the end of query `m`'s step (`EndStep { finish }`), the pool not holding the query. Ghost
    /// state only; restores the invariant.
    fn log_end_step(&mut self, Ghost(m): Ghost<spec::QueryId>, Ghost(finish): Ghost<bool>)
        requires
            old(self).inv(), old(self).queries.at(m) is None,
            old(self).gqueries_of().contains_key(m), old(self).gqueries_of()[m].active,
        ensures
            self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            self.gqueries_of() == old(self).gqueries_of().insert(m, if finish { spec::Query { active: false, ..old(self).gqueries_of()[m] } }
                else { spec::Query { step: old(self).gqueries_of()[m].step + 1, ..old(self).gqueries_of()[m] } }),
            *self == (Behaviour { glog: self.glog, ..*old(self) }),
            self.gissued() == old(self).gissued(),
            self.gnext_seq() == old(self).gnext_seq(),
            self.goutputs() == old(self).goutputs(),
            self.gmanual() == old(self).gmanual(),
            self.grec_of() == old(self).grec_of(), // [ghost-mirrors] no `Store` field in the segment
            self.gtouched() == old(self).gtouched(),
            self.gpending() == snode::cancel(old(self).gpending(), m),
    {
        let ghost id = self.gid();
        let ghost c = self.gcfg@;
        let ghost log0 = self.glog@@;
        let ghost mq = self.gqueries_of()[m];
        let ghost nq = if finish { spec::Query { active: false, ..mq } } else { spec::Query { step: mq.step + 1, ..mq } };
        proof {
            lemma_meta_update(self.queries, self.gqueries_of(), m, nq, c);
            crate::ports::kad::query_log::lemma_end_step_log(c, id, log0, m, finish, self.gnow@);
        }
        proof { let gl_to = crate::ports::kad::query_log::end_step_log(id, log0, m, finish, self.gnow@); let gl_c = self.gcfg@; let gl_id = self.gid(); glog_to(self.glog.borrow_mut(), gl_c, gl_id, gl_to); } // [A21]
        // [ghost-mirrors] the replay's queries are the update (the segment's lemma)
        let ghost pend0 = old(self).gpending(); // [port, K3-5] the pending requests before this segment
        proof {
            lemma_puts_sub(self.queries, pend0, self.gpending(), self.gissued()); // [port, K3-5]
            lemma_waits_cancel(self.queries, pend0, m); // [port, K3-4b]
        }
    }

    /// [port, K3, I] Logs lookup `m`'s report of its closest peers `ps` (`ReportClosest`), the pool not holding the
    /// query. Ghost state only; restores the invariant.
    fn log_report_closest(&mut self, Ghost(m): Ghost<spec::QueryId>, Ghost(ps): Ghost<Set<spec::PeerId>>)
        requires
            old(self).inv(), old(self).queries.at(m) is None,
            old(self).gqueries_of().contains_key(m), old(self).gqueries_of()[m].active, old(self).gqueries_of()[m].kind is FindNode,
            // [port, K7-2] ready and the closest answered peers; with disjoint paths, every path ready and the union of
            // their results (`ReportPaths`)
            crate::protocol::Kademlia::lookup::result_ok(old(self).gqueries_of()[m], ps),
        ensures
            self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            *self == (Behaviour { glog: self.glog, ..*old(self) }),
            self.gissued() == old(self).gissued(),
            self.gnext_seq() == old(self).gnext_seq(),
            self.gmanual() == old(self).gmanual(),
            self.grec_of() == old(self).grec_of(), // [ghost-mirrors] no `Store` field in the segment
            self.gtouched() == old(self).gtouched(),
            self.gpending() == snode::cancel(old(self).gpending(), m),
            self.goutputs() == old(self).goutputs().push(spec::Output::Closest { query: m, peers: ps }),
            // [outputs, K3-10] the output's record, for the event the caller hands the application
            crate::ports::kad::surface::outputs::output_recorded(self.log_of(), old(self).log_of().len() as int + 3,
                |o: spec::Output| o == (spec::Output::Closest { query: m, peers: ps })),
    {
        let ghost id = self.gid();
        let ghost c = self.gcfg@;
        let ghost log0 = self.glog@@;
        let ghost nq = spec::Query { active: false, ..self.gqueries_of()[m] };
        proof {
            lemma_meta_update(self.queries, self.gqueries_of(), m, nq, c);
            if crate::protocol::Kademlia::lookup_defs::is_disjoint(self.gqueries_of()[m]) {
                crate::ports::kad::query_log::lemma_report_paths_log(c, id, log0, m, ps, self.gnow@);
            } else {
                crate::ports::kad::query_log::lemma_report_closest_log(c, id, log0, m, ps, self.gnow@);
            }
        }
        proof { let gl_to = if crate::protocol::Kademlia::lookup_defs::is_disjoint(self.gqueries_of()[m]) {
            crate::ports::kad::query_log::report_paths_log(id, log0, m, ps, self.gnow@) }
            else { crate::ports::kad::query_log::report_closest_log(id, log0, m, ps, self.gnow@) }; let gl_c = self.gcfg@; let gl_id = self.gid(); glog_to(self.glog.borrow_mut(), gl_c, gl_id, gl_to); } // [A21]
        proof { // [outputs, K3-10] the third write of the segment is the outputs, ending in this report
            let s = gl::replay(id, log0);
            let fs = seq![gl::Field::Pending(snode::cancel(s.pending, m)),
                gl::Field::Queries(s.queries.insert(m, spec::Query { active: false, ..s.queries[m] })),
                gl::Field::Outputs(s.outputs.push(spec::Output::Closest { query: m, peers: ps }))];
            if crate::protocol::Kademlia::lookup_defs::is_disjoint(self.gqueries_of()[m]) {
                crate::ports::kad::surface::outputs::lemma_local_seg_write(log0, self.gnow@, fs, snode::Step::ReportPaths { query: m, peers: ps }, 2);
            } else {
                crate::ports::kad::surface::outputs::lemma_local_seg_write(log0, self.gnow@, fs, snode::Step::ReportClosest { query: m, peers: ps }, 2);
            }
        }
        // [ghost-mirrors] the replay's queries are the update (the segment's lemma)
        let ghost pend0 = old(self).gpending(); // [port, K3-5] the pending requests before this segment
        proof {
            lemma_puts_sub(self.queries, pend0, self.gpending(), self.gissued()); // [port, K3-5]
            lemma_waits_cancel(self.queries, pend0, m); // [port, K3-4b]
        }
    }

    /// [port, K3, I] Logs publication `m`'s report (`ReportPut { success }`), the pool not holding the query. Ghost
    /// state only; restores the invariant.
    fn log_report_put(&mut self, Ghost(m): Ghost<spec::QueryId>, Ghost(success): Ghost<bool>)
        requires
            old(self).inv(), old(self).queries.at(m) is None,
            old(self).gqueries_of().contains_key(m), old(self).gqueries_of()[m].active, old(self).gqueries_of()[m].kind is Put,
            success == (old(self).gqueries_of()[m].acks.len() >= old(self).gqueries_of()[m].required),
        ensures
            self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            *self == (Behaviour { glog: self.glog, ..*old(self) }),
            self.gissued() == old(self).gissued(),
            self.gnext_seq() == old(self).gnext_seq(),
            self.gmanual() == old(self).gmanual(),
            self.grec_of() == old(self).grec_of(), // [ghost-mirrors] no `Store` field in the segment
            self.gtouched() == old(self).gtouched(),
            self.gpending() == snode::cancel(old(self).gpending(), m),
            self.goutputs() == old(self).goutputs().push(crate::ports::kad::query_log::put_output(m, old(self).gqueries_of()[m], success)),
            // [outputs, K3-10] the output's record, for the event the caller hands the application
            crate::ports::kad::surface::outputs::output_recorded(self.log_of(), old(self).log_of().len() as int + 3,
                |o: spec::Output| o == crate::ports::kad::query_log::put_output(m, old(self).gqueries_of()[m], success)),
    {
        let ghost id = self.gid();
        let ghost c = self.gcfg@;
        let ghost log0 = self.glog@@;
        let ghost mq = self.gqueries_of()[m];
        let ghost nq = spec::Query { active: false, ..mq };
        proof {
            lemma_meta_update(self.queries, self.gqueries_of(), m, nq, c);
            crate::ports::kad::query_log::lemma_report_put_log(c, id, log0, m, success, self.gnow@);
        }
        proof { let gl_to = crate::ports::kad::query_log::report_put_log(id, log0, m, success, self.gnow@); let gl_c = self.gcfg@; let gl_id = self.gid(); glog_to(self.glog.borrow_mut(), gl_c, gl_id, gl_to); } // [A21]
        proof { // [outputs, K3-10] the third write of the segment is the outputs, ending in this report
            let s = gl::replay(id, log0);
            let fs = seq![gl::Field::Pending(snode::cancel(s.pending, m)),
                gl::Field::Queries(s.queries.insert(m, spec::Query { active: false, ..s.queries[m] })),
                gl::Field::Outputs(s.outputs.push(crate::ports::kad::query_log::put_output(m, s.queries[m], success)))];
            crate::ports::kad::surface::outputs::lemma_local_seg_write(log0, self.gnow@, fs, snode::Step::ReportPut { query: m, success }, 2);
            assert(s.queries[m] == old(self).gqueries_of()[m]);
        }
        // [ghost-mirrors] the replay's queries are the update (the segment's lemma)
        let ghost pend0 = old(self).gpending(); // [port, K3-5] the pending requests before this segment
        proof {
            lemma_puts_sub(self.queries, pend0, self.gpending(), self.gissued()); // [port, K3-5]
            lemma_waits_cancel(self.queries, pend0, m); // [port, K3-4b]
        }
    }

    /// [port, K3, I] Logs the removal of provider `pr`'s expired entry for `kv` (`ExpireProvider`) at the reading `t`,
    /// after the store dropped it from the state `b0`. Ghost state only; restores the invariant.
    fn log_expire_provider(&mut self, Ghost(b0): Ghost<Self>, Ghost(kv): Ghost<spec::Key>, Ghost(pr): Ghost<spec::PeerId>,
        Ghost(ti): Ghost<Instant>)
        requires
            b0.inv(),
            *old(self) == (Behaviour { store: old(self).store, ..b0 }),
            old(self).store.providers_view() == b0.store.providers_view().remove((kv, pr)),
            old(self).store.records_view() == b0.store.records_view(), old(self).store.owner_rank() == b0.store.owner_rank(),
            b0.store.providers_view().contains_key((kv, pr)),
            crate::ports::kad::record::expired_at(b0.store.providers_view()[(kv, pr)].expires, ti),
        ensures
            self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            crate::ports::kad::surface::inputs::quiet(old(self).log_of(), self.log_of()), // [8.6] no packet consumed
            *self == (Behaviour { glog: self.glog, gnow: self.gnow, ..*old(self) }),
    {
        let ghost id = b0.gid();
        let ghost v0 = b0.node_view();
        let ghost pv0 = b0.store.providers_view();
        let ghost t = crate::ports::kad::surface::views::time_of(ti);
        proof {
            reveal(own_ok);
            assert(pr != id);
            assert(!spec::live(v0.providers[(kv, pr)].expires, t));
            crate::ports::kad::query_log::lemma_expire_provider_log(b0.gcfg@, id, b0.glog@@, kv, pr, t);
            assert(self.node_view().providers =~= v0.providers.remove((kv, pr)));
            assert(self.node_view().store =~= v0.store);
            assert(self.node_view().provided =~= v0.provided) by {
                let pv1 = self.store.providers_view();
                assert forall|k: spec::Key| #[trigger] self.node_view().provided.contains_key(k) <==> v0.provided.contains_key(k) by {
                    if pv1.contains_key((k, id)) { assert(pv1.dom().filter(|kp: (spec::Key, spec::PeerId)| kp.1 == id).contains((k, id))); }
                    if pv0.contains_key((k, id)) { assert(pv0.dom().filter(|kp: (spec::Key, spec::PeerId)| kp.1 == id).contains((k, id)));
                        assert(pv1.dom().filter(|kp: (spec::Key, spec::PeerId)| kp.1 == id).contains((k, id))); }
                }
            }
            lemma_own_remove(pv0, id, (kv, pr));
        }
        proof { let gl_to = crate::ports::kad::query_log::expire_provider_log(id, b0.glog@@, kv, pr, t); let gl_c = self.gcfg@; let gl_id = self.gid(); glog_to(self.glog.borrow_mut(), gl_c, gl_id, gl_to); } // [A21]
        self.gnow = Ghost(t);
    }

    /// Adds a known listen address of a peer participating in the DHT to the
    /// routing table.
    ///
    /// Explicitly adding addresses of peers serves two purposes:
    ///
    ///   1. In order for a node to join the DHT, it must know about at least one other node of the
    ///      DHT.
    ///
    ///   2. When a remote peer initiates a connection and that peer is not yet in the routing
    ///      table, the `Kademlia` behaviour must be informed of an address on which that peer is
    ///      listening for connections before it can be added to the routing table from where it can
    ///      subsequently be discovered by all peers in the DHT.
    ///
    /// If the routing table has been updated as a result of this operation,
    /// a [`Event::RoutingUpdated`] event is emitted.
    pub fn add_address(&mut self, peer: &PeerId, address: Multiaddr) -> (r: RoutingUpdate)
        requires old(self).inv(), // [port, K3] contract
        ensures self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            // [A24, KIO] no I/O: both records as they were
            crate::protocol::ghost_log_io::sent_same(old(self).sent_of(), self.sent_of()),
            crate::protocol::ghost_log_io::recvd_same(old(self).recvd_of(), self.recvd_of()),
            // [IOMatch-app] a pending result: the peer is its bucket's candidate. (A success is not bound: the bucket lookup
            // that builds the event's range may apply a pending entry and evict the peer, as upstream does.)
            r is Pending ==> crate::ports::kad::surface::app::pending_in_table(old(self).gid(), self.log_of(), peer_rank(*peer)),
    {
        // ensuring address is a fully-qualified /p2p multiaddr
        let Ok(address) = address.with_p2p(*peer) else {
            return RoutingUpdate::Failed;
        };
        let key = kbucket::Key::from(*peer);
        self.catch_up(); // [port, K3, I]
        let ghost log0 = self.glog@@;
        let ghost t0 = self.kbuckets;
        let ghost v0 = self.node_view();
        let ghost man0 = self.gmanual();
        let ghost rk = kbucket::key_rank(key);
        let ghost i = spec::bucket_of(self.gid(), rk);
        proof { reveal(table_inv); kbucket::lemma_key_clone_keeps_rank::<PeerId>(); }
        match self.kbuckets.entry(&key) {
            Some(kbucket::Entry::Present(mut entry, _)) => {
                let ghost mid = *entry.0.bucket; // [port, K3, I]
                if entry.value().insert(address) {
                    let ghost b1 = *entry.0.bucket; // [port, K3, I]
                    proof { b1.lemma_keeps_keys(&mid); }
                    // [port, K3, I] the event's fields are bound in order, so that the table's segments can be logged
                    // between the two lookups
                    let addresses = entry.value().clone();
                    proof { entry.0.bucket.lemma_keeps_keys(&b1); }
                    self.log_lookup(Ghost(log0), Ghost(t0), Ghost(v0), Ghost(i), Ghost(mid.view_b()), Ghost(mid.spec_gnow()),
                        Ghost(self.kbuckets.bucket_view(i as int)), Ghost(man0), Ghost(snode::Step::DropPending { bucket: i }));
                    let ghost log1 = self.glog@@;
                    let ghost t1 = self.kbuckets;
                    let ghost v1 = self.node_view();
                    proof { reveal(table_inv); }
                    let bucket_range = self
                        .kbuckets
                        .bucket(&key)
                        .map(|b| b.range())
                        .expect("Not kbucket::Entry::SelfEntry.");
                    self.log_maint(Ghost(log1), Ghost(t1), Ghost(v1));
                    self.queued_events
                        .push_back(ToSwarm::GenerateEvent(Event::RoutingUpdated {
                            peer: *peer,
                            is_new_peer: false,
                            addresses,
                            old_peer: None,
                            bucket_range,
                        }))
                } else {
                    proof { entry.0.bucket.lemma_keeps_keys(&mid); }
                    self.log_lookup(Ghost(log0), Ghost(t0), Ghost(v0), Ghost(i), Ghost(mid.view_b()), Ghost(mid.spec_gnow()),
                        Ghost(self.kbuckets.bucket_view(i as int)), Ghost(man0), Ghost(snode::Step::DropPending { bucket: i }));
                }
                RoutingUpdate::Success
            }
            Some(kbucket::Entry::Pending(mut entry, _)) => {
                let ghost mid = *entry.0.bucket; // [port, K3, I]
                entry.value().insert(address);
                proof { entry.0.bucket.lemma_keeps_keys(&mid); }
                self.log_lookup(Ghost(log0), Ghost(t0), Ghost(v0), Ghost(i), Ghost(mid.view_b()), Ghost(mid.spec_gnow()),
                    Ghost(self.kbuckets.bucket_view(i as int)), Ghost(man0), Ghost(snode::Step::DropPending { bucket: i }));
                proof { // [IOMatch-app] the peer's bucket, as the log's table reads it
                    crate::ports::kad::kbucket::axiom_asref_key(&key);
                    crate::ports::kad::surface::views::axiom_rank_of_peer_kb(*peer);
                    reveal(table_inv);
                    assert(gl::replay(self.gid(), self.glog@@) == self.node_view());
                    lemma_bkt_table_of(gl::replay(self.gid(), self.glog@@), self.gtouched(), self.gtab@, i);
                }
                RoutingUpdate::Pending
            }
            Some(kbucket::Entry::Absent(entry)) => {
                let ghost mid = *entry.0.bucket; // [port, K3, I]
                let addresses = Addresses::new(address);
                let status = if self.connected_peers.contains(peer) {
                    NodeStatus::Connected
                } else {
                    NodeStatus::Disconnected
                };
                match entry.insert(addresses.clone(), status) {
                    kbucket::InsertResult::Inserted => {
                        // [port, K3, I] one segment: the application adds the peer
                        proof { mid.lemma_view_len(); }
                        self.log_lookup(Ghost(log0), Ghost(t0), Ghost(v0), Ghost(i), Ghost(mid.view_b()), Ghost(mid.spec_gnow()),
                            Ghost(self.kbuckets.bucket_view(i as int)), Ghost(man0.insert(rk)),
                            Ghost(snode::Step::ManualInsert { peer: rk, connected: status == NodeStatus::Connected }));
                        let ghost log1 = self.glog@@;
                        let ghost t1 = self.kbuckets;
                        let ghost v1 = self.node_view();
                        proof { reveal(table_inv); }
                        let ghost st0 = self.bootstrap_status; // [port, K7-1]
                        self.bootstrap_on_low_peers();
                        proof { lemma_boot_ok(self.queries, st0, self.queries, self.bootstrap_status); } // [port, K7-1]
                        self.log_maint(Ghost(log1), Ghost(t1), Ghost(v1));
                        let ghost log2 = self.glog@@;
                        let ghost t2 = self.kbuckets;
                        let ghost v2 = self.node_view();
                        proof { reveal(table_inv); }
                        // [port, K3, I] the event's last field is bound before the push, so that its lookup can be logged
                        let bucket_range = self
                            .kbuckets
                            .bucket(&key)
                            .map(|b| b.range())
                            .expect("Not kbucket::Entry::SelfEntry.");
                        self.log_maint(Ghost(log2), Ghost(t2), Ghost(v2));

                        self.queued_events.push_back(ToSwarm::GenerateEvent(
                            Event::RoutingUpdated {
                                peer: *peer,
                                is_new_peer: true,
                                addresses,
                                old_peer: None,
                                bucket_range,
                            },
                        ));
                        RoutingUpdate::Success
                    }
                    kbucket::InsertResult::Full => {
                        crate::ports::kad::shims::tracing::debug!(%peer, "Bucket full. Peer not added to routing table");
                        self.log_lookup(Ghost(log0), Ghost(t0), Ghost(v0), Ghost(i), Ghost(mid.view_b()), Ghost(mid.spec_gnow()),
                            Ghost(self.kbuckets.bucket_view(i as int)), Ghost(man0), Ghost(snode::Step::DropPending { bucket: i })); // [port, K3, I]
                        RoutingUpdate::Failed
                    }
                    kbucket::InsertResult::Pending { disconnected } => {
                        // [port, K3, I] one segment at the insertion's clock reading: the peer becomes the candidate
                        let ghost cand = self.kbuckets.bucket_view(i as int).pending.unwrap();
                        self.gnow = Ghost(self.kbuckets.bucket_at(i as int).spec_gnow());
                        proof { mid.lemma_view_len(); }
                        self.log_lookup(Ghost(log0), Ghost(t0), Ghost(v0), Ghost(i), Ghost(mid.view_b()), Ghost(mid.spec_gnow()),
                            Ghost(self.kbuckets.bucket_view(i as int)), Ghost(man0.insert(rk)),
                            Ghost(snode::Step::SetPending { peer: rk, connected: cand.connected, deadline: cand.deadline, manual: true }));
                        self.queued_events.push_back(ToSwarm::Dial {
                            opts: DialOpts::peer_id(disconnected.into_preimage()).build(),
                        });
                        proof { // [IOMatch-app] the peer's bucket, as the log's table reads it
                            crate::ports::kad::kbucket::axiom_asref_key(&key);
                            crate::ports::kad::surface::views::axiom_rank_of_peer_kb(*peer);
                            reveal(table_inv);
                            assert(gl::replay(self.gid(), self.glog@@) == self.node_view());
                            lemma_bkt_table_of(gl::replay(self.gid(), self.glog@@), self.gtouched(), self.gtab@, i);
                        }
                        RoutingUpdate::Pending
                    }
                }
            }
            None => RoutingUpdate::Failed,
        }
    }

    /// Removes an address of a peer from the routing table.
    ///
    /// If the given address is the last address of the peer in the
    /// routing table, the peer is removed from the routing table
    /// and `Some` is returned with a view of the removed entry.
    /// The same applies if the peer is currently pending insertion
    /// into the routing table.
    ///
    /// If the given peer or address is not in the routing table,
    /// this is a no-op.
    pub fn remove_address(
        &mut self,
        peer: &PeerId,
        address: &Multiaddr,
    ) -> (r: Option<kbucket::EntryView<kbucket::Key<PeerId>, Addresses>>)
        requires old(self).inv(), // [port, K3] contract
        ensures self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            // [A24, KIO] no I/O: both records as they were
            crate::protocol::ghost_log_io::sent_same(old(self).sent_of(), self.sent_of()),
            crate::protocol::ghost_log_io::recvd_same(old(self).recvd_of(), self.recvd_of()),
            r is Some ==> crate::ports::kad::surface::app::out_of_table(old(self).gid(), self.log_of(), peer_rank(*peer)), // [IOMatch-app] the peer's entry is gone
    {
        let address = &address.to_owned().with_p2p(*peer).ok()?;
        let key = kbucket::Key::from(*peer);
        self.catch_up(); // [port, K3, I]
        let ghost log0 = self.glog@@;
        let ghost t0 = self.kbuckets;
        let ghost v0 = self.node_view();
        let ghost man0 = self.gmanual();
        proof { reveal(table_inv); }
        // [port, K3, I] the entry and the result are bound so that the segments can be logged before returning
        let e = self.kbuckets.entry(&key)?;
        let ghost i = crate::protocol::Kademlia::types::bucket_of(t0.local_rank(), kbucket::key_rank(key));
        let ghost rk = kbucket::key_rank(key);
        let ghost mid = e.lent();
        let ghost step = match e {
            kbucket::Entry::Present(..) => snode::Step::RemoveEntry { peer: rk },
            _ => snode::Step::DropPending { bucket: i },
        };
        let ghost removed: bool;
        let r = match e {
            kbucket::Entry::Present(mut entry, _) => {
                let ghost b0 = *entry.0.bucket; // [port, K3, I]
                if entry.value().remove(address).is_err() {
                    proof { entry.0.bucket.lemma_keeps_keys(&b0); removed = true; }
                    Some(entry.remove()) // it is the last address, thus remove the peer.
                } else {
                    proof { entry.0.bucket.lemma_keeps_keys(&b0); removed = false; }
                    None
                }
            }
            kbucket::Entry::Pending(mut entry, _) => {
                let ghost b0 = *entry.0.bucket; // [port, K3, I]
                if entry.value().remove(address).is_err() {
                    proof { entry.0.bucket.lemma_keeps_keys(&b0); removed = true; }
                    Some(entry.remove()) // it is the last address, thus remove the peer.
                } else {
                    proof { entry.0.bucket.lemma_keeps_keys(&b0); removed = false; }
                    None
                }
            }
            kbucket::Entry::Absent(..) => { proof { removed = false; } None }
        };
        let ghost fin = self.kbuckets.bucket_view(i as int);
        proof {
            reveal(table_inv);
            let s1 = crate::ports::kad::table_log::with_bucket(gl::replay(self.gid(), log0), i, mid.view_b());
            crate::ports::kad::table_log::lemma_with_bucket(gl::replay(self.gid(), log0), i, mid.view_b());
            assert(crate::protocol::Kademlia::types::bucket_of(s1.id, rk) == i);
            assert(kbucket::placed(fin, self.gid(), i));
        }
        self.log_lookup(Ghost(log0), Ghost(t0), Ghost(v0), Ghost(i), Ghost(mid.view_b()), Ghost(mid.spec_gnow()), Ghost(fin),
            Ghost(man0), Ghost(step));
        proof { // [IOMatch-app] the peer's bucket, as the log's table reads it
            crate::ports::kad::kbucket::axiom_asref_key(&key);
            crate::ports::kad::surface::views::axiom_rank_of_peer_kb(*peer);
            reveal(table_inv);
            assert(gl::replay(self.gid(), self.glog@@) == self.node_view());
            lemma_bkt_table_of(gl::replay(self.gid(), self.glog@@), self.gtouched(), self.gtab@, i);
        }
        r
    }

    /// Removes a peer from the routing table.
    ///
    /// Returns `None` if the peer was not in the routing table,
    /// not even pending insertion.
    pub fn remove_peer(
        &mut self,
        peer: &PeerId,
    ) -> (r: Option<kbucket::EntryView<kbucket::Key<PeerId>, Addresses>>)
        requires old(self).inv(), // [port, K3] contract
        ensures self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            // [A24, KIO] no I/O: both records as they were
            crate::protocol::ghost_log_io::sent_same(old(self).sent_of(), self.sent_of()),
            crate::protocol::ghost_log_io::recvd_same(old(self).recvd_of(), self.recvd_of()),
            r is Some ==> crate::ports::kad::surface::app::out_of_table(old(self).gid(), self.log_of(), peer_rank(*peer)), // [IOMatch-app] the peer's entry is gone
    {
        let key = kbucket::Key::from(*peer);
        self.catch_up(); // [port, K3, I]
        let ghost log0 = self.glog@@;
        let ghost t0 = self.kbuckets;
        let ghost v0 = self.node_view();
        let ghost man0 = self.gmanual();
        proof { reveal(table_inv); }
        // [port, K3, I] the entry and the result are bound so that the segments can be logged before returning
        let e = self.kbuckets.entry(&key)?;
        let ghost i = crate::protocol::Kademlia::types::bucket_of(t0.local_rank(), kbucket::key_rank(key));
        let ghost rk = kbucket::key_rank(key);
        let ghost mid = e.lent();
        let ghost step = match e {
            kbucket::Entry::Present(..) => snode::Step::RemoveEntry { peer: rk },
            _ => snode::Step::DropPending { bucket: i },
        };
        let r = match e {
            kbucket::Entry::Present(entry, _) => Some(entry.remove()),
            kbucket::Entry::Pending(entry, _) => Some(entry.remove()),
            kbucket::Entry::Absent(..) => None,
        };
        let ghost fin = self.kbuckets.bucket_view(i as int);
        proof {
            reveal(table_inv);
            let s1 = crate::ports::kad::table_log::with_bucket(gl::replay(self.gid(), log0), i, mid.view_b());
            crate::ports::kad::table_log::lemma_with_bucket(gl::replay(self.gid(), log0), i, mid.view_b());
            assert(crate::protocol::Kademlia::types::bucket_of(s1.id, rk) == i);
            assert(kbucket::placed(fin, self.gid(), i));
        }
        self.log_lookup(Ghost(log0), Ghost(t0), Ghost(v0), Ghost(i), Ghost(mid.view_b()), Ghost(mid.spec_gnow()), Ghost(fin),
            Ghost(man0), Ghost(step));
        proof { // [IOMatch-app] the peer's bucket, as the log's table reads it
            crate::ports::kad::kbucket::axiom_asref_key(&key);
            crate::ports::kad::surface::views::axiom_rank_of_peer_kb(*peer);
            reveal(table_inv);
            assert(gl::replay(self.gid(), self.glog@@) == self.node_view());
            lemma_bkt_table_of(gl::replay(self.gid(), self.glog@@), self.gtouched(), self.gtab@, i);
        }
        r
    }

    /// Returns an iterator over all non-empty buckets in the routing table.
    #[verifier::external_body] // [port, K3] iterator adapters over `KBucketsTable::iter`; trusted for what it states
    #[verifier::deprecated_postcondition_mut_ref_style(false)] // [port, K3]
    pub fn kbuckets(
        &mut self,
    ) -> impl Iterator<Item = kbucket::KBucketRef<'_, kbucket::Key<PeerId>, Addresses>>
        ensures old(self).walked(&*final(self)), // [port, K3] once the iterator is dropped (`lemma_walked_inv`)
    {
        self.kbuckets.iter().filter(|b| !b.is_empty())
    }

    /// Returns the k-bucket for the distance to the given key.
    ///
    /// Returns `None` if the given key refers to the local key.
    #[verifier::external_body] // [port, K3] `KBucketsTable::bucket` through a generic `Into`; trusted for what it states
    #[verifier::deprecated_postcondition_mut_ref_style(false)] // [port, K3]
    pub fn kbucket<K>(
        &mut self,
        key: K,
    ) -> Option<kbucket::KBucketRef<'_, kbucket::Key<PeerId>, Addresses>>
    where
        K: Into<kbucket::Key<K>> + Clone,
        ensures old(self).walked(&*final(self)), // [port, K3] once the bucket is dropped (`lemma_walked_inv`)
    {
        self.kbuckets.bucket(&key.into())
    }

    /// Initiates an iterative query for the closest peers to the given key.
    ///
    /// The result of the query is delivered in a
    /// [`Event::OutboundQueryProgressed`] with `result` [`QueryResult::GetClosestPeers`].
    pub fn get_closest_peers<K>(&mut self, key: K) -> (r: QueryId)
    where
        K: Into<kbucket::Key<K>> + Into<Vec<u8>> + Clone,
        requires old(self).inv(), // [port, K3] contract
        ensures self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            // [A24, KIO] no I/O: both records as they were
            crate::protocol::ghost_log_io::sent_same(old(self).sent_of(), self.sent_of()),
            crate::protocol::ghost_log_io::recvd_same(old(self).recvd_of(), self.recvd_of()),
            crate::ports::kad::surface::app::started(old(self).gid(), old(self).log_of(), self.log_of(), r, spec::QueryKind::FindNode { key: crate::ports::kad::surface::app::target_key(key), count: 20 }), // [IOMatch-app]
    {
        // [port, K3, T9-call] `K_VALUE` -> the forward `k_value()` (the constant is outside `verus!`)
        self.get_closest_peers_inner(key, crate::ports::kad::query::k_value())
    }

    /// Initiates an iterative query for the closest peers to the given key.
    /// The expected responding peers is specified by `num_results`
    /// Note that the result is capped after exceeds K_VALUE
    ///
    /// The result of the query is delivered in a
    /// [`Event::OutboundQueryProgressed`] with `result` [`QueryResult::GetClosestPeers`].
    pub fn get_n_closest_peers<K>(&mut self, key: K, num_results: NonZeroUsize) -> (r: QueryId)
    where
        K: Into<kbucket::Key<K>> + Into<Vec<u8>> + Clone,
        requires old(self).inv(), // [port, K3] contract
        ensures self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            // [A24, KIO] no I/O: both records as they were
            crate::protocol::ghost_log_io::sent_same(old(self).sent_of(), self.sent_of()),
            crate::protocol::ghost_log_io::recvd_same(old(self).recvd_of(), self.recvd_of()),
            crate::ports::kad::surface::app::started(old(self).gid(), old(self).log_of(), self.log_of(), r, spec::QueryKind::FindNode { key: crate::ports::kad::surface::app::target_key(key), // [IOMatch-app]
                count: if num_results.get() <= 20 { num_results.get() as nat } else { 20 } }),
    {
        // The inner code never expect higher than K_VALUE results to be returned.
        // And removing such cap will be tricky,
        // since it would involve forging a new key and additional requests.
        // Hence bound to K_VALUE here to set clear expectation and prevent unexpected behaviour.
        // [port, K3, T9-call] `std::cmp::min(num_results, K_VALUE)` -> `nonzero_min(num_results, k_value())` (vstd
        // specifies no `Ord` for `NonZero`; the constant is outside `verus!`)
        let capped_num_results = crate::ports::kad::shims::std_specs::nonzero_min(num_results, crate::ports::kad::query::k_value());
        self.get_closest_peers_inner(key, capped_num_results)
    }

    fn get_closest_peers_inner<K>(&mut self, key: K, num_results: NonZeroUsize) -> (r: QueryId)
    where
        K: Into<kbucket::Key<K>> + Into<Vec<u8>> + Clone,
        requires old(self).inv(), num_results.get() <= 20, // [port, K3] contract: at most `K_VALUE` results (the callers cap)
        ensures self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            self.gsent == old(self).gsent, self.grecvd == old(self).grecvd, // [A24, KIO] no I/O: both records as they were
            crate::ports::kad::surface::app::started(old(self).gid(), old(self).log_of(), self.log_of(), r, spec::QueryKind::FindNode { key: crate::ports::kad::surface::app::target_key(key), count: num_results.get() as nat }), // [IOMatch-app]
    {
        self.catch_up(); // [port, K3, I]
        // [port, K3, T9-call, KG23] the two conversions of the application's key, through forwards that state them
        let target: kbucket::Key<K> = kbucket::into_kbucket_key_k3(&key);
        let key: Vec<u8> = kbucket::into_vec_k3(key);
        let info = QueryInfo::GetClosestPeers {
            key,
            step: ProgressStep::first(),
            num_results,
        };
        let ghost log1 = self.glog@@; // [port, K3, I]
        let ghost t0 = self.kbuckets;
        let ghost v1 = self.node_view();
        let ghost p0 = self.queries;
        // [port, K3, T9-call] `.collect()` into a `Vec` -> the forward `collect_vec` (vstd's `collect` specification
        // does not reach an opaque `impl Iterator`)
        let peer_keys: Vec<kbucket::Key<PeerId>> = crate::ports::kad::shims::std_specs::collect_vec(self.kbuckets.closest_keys(&target));
        let ghost rem = peer_keys@;
        let ghost tkb = kbucket::into_kb(target);
        proof {
            lemma_query_cfg(self.queries, self.gqueries_of(), self.gcfg@);
            lemma_seeds_of(rem, self.kbuckets);
            crate::ports::kad::shims::std_specs::axiom_vec_into_iter(peer_keys);
        }
        let id = self.queries.add_iter_closest(target, peer_keys, info);
        // [port, K3, I] the lookup's start: `StartQuery(FindNode)` for the target's key (the walk's target) and its seeds
        let ghost cs = self.queries.pool()[id].cands();
        proof {
            assert(seeds_ok(seeds_of(rem), cs, self.kbuckets));
            reveal(table_inv); // KG16: the replication parameter is `K_VALUE`, at least the number asked for
            vstd::std_specs::nonzero::axiom_nonzero_is_not_zero(num_results);
        }
        let ghost seeds = choose|sq: Seq<spec::PeerId>| seeds_ok(sq, cs, self.kbuckets);
        proof { lemma_fresh_paths(self.queries.pool()[id]); } // [port, K7-2]
        self.log_new_query(Ghost(log1), Ghost(t0), Ghost(v1), Ghost(p0), Ghost(id),
            Ghost(spec::QueryKind::FindNode { key: crate::ports::kad::surface::views::key_of_kb(tkb), count: num_results.get() as nat }), Ghost(0), Ghost(seeds));
        id
    }

    /// Returns all peers ordered by distance to the given key; takes peers from local routing table
    /// only.
    #[verifier::external] // [port, K2] not yet verified
    pub fn get_closest_local_peers<'a, K: Clone>(
        &'a mut self,
        key: &'a kbucket::Key<K>,
    ) -> impl Iterator<Item = kbucket::Key<PeerId>> + 'a {
        self.kbuckets.closest_keys(key)
    }

    /// Finds the closest peers to a `key` in the context of a request by the `source` peer, such
    /// that the `source` peer is never included in the result.
    ///
    /// Takes peers from local routing table only. Only returns number of peers equal to configured
    /// replication factor.
    #[verifier::external_body] // [port, K3] iterator adapters over `KBucketsTable::closest`; trusted for what it states
    #[verifier::deprecated_postcondition_mut_ref_style(false)] // [port, K3]
    pub fn find_closest_local_peers<'a, K: Clone>(
        &'a mut self,
        key: &'a kbucket::Key<K>,
        source: &'a PeerId,
    ) -> (r: impl Iterator<Item = KadPeer> + 'a)
        ensures // [port, K3] the walk applies pending candidates; the peers are the reply of `reply.rs` over the table
                // it leaves, cut at `K_VALUE`
            old(self).walked(&*final(self)),
            r.obeys_prophetic_iter_laws(), r.produces().all(|p: bool| p),
            r.remaining().map_values(|p: KadPeer| peer_rank(p.node_id))
                == final(self).closest_of(key.spec_bytes(), peer_rank(*source), 20),
    {
        self.kbuckets
            .closest(key)
            .filter(move |e| e.node.key.preimage() != source)
            .take(K_VALUE.get())
            .map(KadPeer::from)
    }

    /// Performs a lookup for a record in the DHT.
    ///
    /// The result of this operation is delivered in a
    /// [`Event::OutboundQueryProgressed`] with `result` [`QueryResult::GetRecord`].
    pub fn get_record(&mut self, key: record::Key) -> (r: QueryId)
        requires old(self).inv(), // [port, K3] contract
        ensures self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            // [A24, KIO] no I/O: both records as they were
            crate::protocol::ghost_log_io::sent_same(old(self).sent_of(), self.sent_of()),
            crate::protocol::ghost_log_io::recvd_same(old(self).recvd_of(), self.recvd_of()),
            crate::ports::kad::surface::app::started(old(self).gid(), old(self).log_of(), self.log_of(), r, spec::QueryKind::Get { key: crate::ports::kad::surface::views::key_view(key) }), // [IOMatch-app]
    {
        self.catch_up(); // [port, K3, I]
        let ghost kv = crate::ports::kad::surface::views::key_view(key);
        let ghost mut tnow: nat = unread_now(self.glog@@); // [port, K3, I] the clock reading, once it is taken
        let record = if let Some(record) = self.store.get(&key) {
            // [port, K3, I] the reading is bound so that ghost code can name it (same evaluation order)
            let now = Instant::now();
            proof { tnow = crate::ports::kad::surface::views::time_of(now); }
            // [port, K3, T9-call] `record.is_expired(now)` (auto-deref) -> through the forward `cow_record_ref`
            if crate::ports::kad::shims::std_specs::cow_record_ref(&record).is_expired(now) {
                let ghost log0 = self.glog@@; // [port, K3, I]
                let ghost v0 = self.node_view();
                self.store.remove(&key);
                // [port, K3, I] one segment: Expire
                proof {
                    assert(!spec::live(v0.store[kv].expires, tnow));
                    crate::ports::kad::query_log::lemma_expire_log(self.gcfg@, self.gid(), log0, kv, tnow);
                    assert(self.node_view().store =~= v0.store.remove(kv));
                    assert(self.node_view().providers =~= v0.providers);
                    assert(self.node_view().provided =~= v0.provided);
                }
                let ghost g0 = self.grec_of(); // [ghost-mirrors] the provenance before the log grows
                proof { let gl_to = crate::ports::kad::query_log::expire_log(self.gid(), log0, kv, tnow); let gl_c = self.gcfg@; let gl_id = self.gid(); glog_to(self.glog.borrow_mut(), gl_c, gl_id, gl_to); } // [A21]
                proof {
                    lemma_grec_of(*self, g0);
                    assert(self.node_view().store =~= v0.store.remove(kv));
                }
                self.gnow = Ghost(tnow);
                None
            } else {
                proof { assert(self.node_view().store.contains_key(kv) && spec::live(self.node_view().store[kv].expires, tnow)); }
                Some(PeerRecord {
                    peer: None,
                    record: crate::ports::kad::shims::std_specs::cow_record_owned(record), // [port, K3, T9-call] `record.into_owned()`
                })
            }
        } else {
            None
        };

        let step = ProgressStep::first();

        let target = kbucket::Key::new(key.clone());
        let info = if record.is_some() {
            QueryInfo::GetRecord {
                key,
                step: step.next(),
                found_a_record: true,
                cache_candidates: BTreeMap::new(),
            }
        } else {
            QueryInfo::GetRecord {
                key,
                step,
                found_a_record: false,
                cache_candidates: BTreeMap::new(),
            }
        };
        let ghost log1 = self.glog@@; // [port, K3, I]
        let ghost t0 = self.kbuckets;
        let ghost v1 = self.node_view();
        let ghost p0 = self.queries;
        let peers = self.kbuckets.closest_keys(&target);
        let ghost rem = peers.remaining();
        proof {
            lemma_query_cfg(self.queries, gl::replay(peer_rank(self.local_peer_id), self.glog@@).queries /* [ghost-mirrors] gqueries_of(), field-wise: `peers` borrows the table */, self.gcfg@);
            assert(crate::ports::kad::shims::std_specs::into_iter_remaining::<kbucket::Key<PeerId>, _>(peers) == rem);
            assert(forall|i: int| 0 <= i < rem.len() ==> kbucket::honest_key(#[trigger] rem[i]));
        }
        let id = self.queries.add_iter_closest(target.clone(), peers, info);
        // [port, K3, I] the lookup's start: `StartQuery(Get)` and its seeds
        let ghost cs = self.queries.pool()[id].cands();
        proof {
            lemma_seeds_of(rem, self.kbuckets);
            assert(seeds_ok(seeds_of(rem), cs, self.kbuckets));
        }
        let ghost seeds = choose|sq: Seq<spec::PeerId>| seeds_ok(sq, cs, self.kbuckets);
        proof { lemma_fresh_paths(self.queries.pool()[id]); } // [port, K7-2]
        self.log_new_query(Ghost(log1), Ghost(t0), Ghost(v1), Ghost(p0), Ghost(id),
            Ghost(spec::QueryKind::Get { key: kv }), Ghost(0), Ghost(seeds));

        // No queries were actually done for the results yet.
        let stats = QueryStats::empty();

        if let Some(record) = record {
            // [port, K3, I] one segment: the local hit (`ReportLocal`, failure-log #18), at the expiry check's reading
            let ghost log2 = self.glog@@;
            let ghost v2 = self.node_view();
            proof { crate::ports::kad::query_log::lemma_local_hit_log(self.gcfg@, self.gid(), log2, id.idx(), kv, tnow); }
            proof { let gl_to = crate::ports::kad::query_log::local_hit_log(self.gid(), log2, id.idx(), kv, tnow); let gl_c = self.gcfg@; let gl_id = self.gid(); glog_to(self.glog.borrow_mut(), gl_c, gl_id, gl_to); } // [A21]
            self.gnow = Ghost(tnow);
            proof {
                assert(self.node_view().store =~= v2.store);
                assert(self.node_view().providers =~= v2.providers);
                assert(self.node_view().provided =~= v2.provided);
            }
            let ghost qb = self.queued_events@;
            let ghost gev = Event::OutboundQueryProgressed { id, result: QueryResult::GetRecord(Ok(GetRecordOk::FoundRecord(record))), step, stats };
            self.queued_events
                .push_back(ToSwarm::GenerateEvent(Event::OutboundQueryProgressed {
                    id,
                    result: QueryResult::GetRecord(Ok(GetRecordOk::FoundRecord(record))),
                    step,
                    stats,
                }));
            proof { // [outputs, K3-10] the event is the segment's output: the record found in the node's own store
                let o = spec::Output::FoundLocal { query: id.idx(), record: v2.store[kv] };
                crate::ports::kad::surface::outputs::lemma_local_seg_write(log2, tnow, seq![gl::Field::Outputs(v2.outputs.push(o))],
                    snode::Step::ReportLocal { query: id.idx() }, 0);
                assert(crate::ports::kad::surface::outputs::recorded(self.glog@@, log2.len() as int + 1) == Some(o));
                assert(v2.store[kv] == record_view(self.store.records_view()[kv], self.grec_of()[kv]));
                crate::ports::kad::surface::outputs::lemma_event_ok_witness(gev, self.glog@@, log2.len() as int + 1, o);
                lemma_queue_extend(qb, self.queued_events@, self.gid(), self.glog@@, self.glog@@);
            }
        }

        id
    }

    /// Stores a record in the DHT, locally as well as at the nodes
    /// closest to the key as per the xor distance metric.
    ///
    /// Returns `Ok` if a record has been stored locally, providing the
    /// `QueryId` of the initial query that replicates the record in the DHT.
    /// The result of the query is eventually reported as a
    /// [`Event::OutboundQueryProgressed`] with `result` [`QueryResult::PutRecord`].
    ///
    /// The record is always stored locally with the given expiration. If the record's
    /// expiration is `None`, the common case, it does not expire in local storage
    /// but is still replicated with the configured record TTL. To remove the record
    /// locally and stop it from being re-published in the DHT, see [`Behaviour::remove_record`].
    ///
    /// After the initial publication of the record, it is subject to (re-)replication
    /// and (re-)publication as per the configured intervals. Periodic (re-)publication
    /// does not update the record's expiration in local storage, thus a given record
    /// with an explicit expiration will always expire at that instant and until then
    /// is subject to regular (re-)replication and (re-)publication.
    pub fn put_record(
        &mut self,
        mut record: Record,
        quorum: Quorum,
    ) -> (r: Result<QueryId, store::Error>)
        requires old(self).inv(), // [port, K3] contract
        ensures self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            // [A24, KIO] no I/O: both records as they were
            crate::protocol::ghost_log_io::sent_same(old(self).sent_of(), self.sent_of()),
            crate::protocol::ghost_log_io::recvd_same(old(self).recvd_of(), self.recvd_of()),
            // [IOMatch-app] a publication of the record given, or none
            r matches Ok(q) ==> crate::ports::kad::surface::app::started_put(old(self).gid(), old(self).log_of(), self.log_of(), q, crate::ports::kad::surface::views::key_view(record.key), crate::ports::kad::surface::views::value_of(record.value@), false),
            r is Err ==> crate::ports::kad::surface::app::none_started(old(self).gid(), old(self).log_of(), self.log_of()),
    {
        self.catch_up(); // [port, K3, I]
        let ghost log0 = self.glog@@;
        let ghost v0 = self.node_view();
        record.publisher = Some(*self.kbuckets.local_key().preimage());
        self.store.put(record.clone())?;
        // [port, K3, I] one segment: PublishLocal (the store half; the publication query is K3-6's)
        let ghost kv = crate::ports::kad::surface::views::key_view(record.key);
        let ghost dl = crate::ports::kad::surface::views::deadline_view(record.expires);
        // [ghost-mirrors] the record's provenance after the store, logged with it
        let ghost g2 = self.grec_of().insert(kv, (dl, 0nat));
        let ghost fs = seq![gl::Field::Store(store_view(self.store.records_view(), g2))];
        let ghost step = snode::Step::PublishLocal {
            key: kv, value: crate::ports::kad::surface::views::value_of(record.value@), expires: dl };
        proof {
            assert(store_view(self.store.records_view(), g2) =~= v0.store.insert(kv,
                spec::Record { key: kv, value: crate::ports::kad::surface::views::value_of(record.value@), publisher: v0.id,
                    expires: dl, origin: dl, hops: 0 }));
            assert(fs.drop_last() =~= Seq::<gl::Field>::empty());
            assert(gl::apply_sets(v0, fs.drop_last()) == v0);
            assert(gl::apply_sets(v0, fs) == gl::apply_set(v0, fs.last()));
            gl::lemma_local_seg(self.gcfg@, self.gid(), log0, self.gnow@, fs, step);
        }
        proof { let gl_to = gl::local_seg(log0, self.gnow@, fs, step); let gl_c = self.gcfg@; let gl_id = self.gid(); glog_to(self.glog.borrow_mut(), gl_c, gl_id, gl_to); } // [A21]
        proof {
            lemma_grec_of(*self, g2);
            assert(self.node_view().store =~= store_view(self.store.records_view(), g2));
            assert(self.node_view().providers =~= v0.providers);
            assert(self.node_view().provided =~= v0.provided);
            assert(self.node_view() == gl::apply_sets(v0, fs));
        }
        let ghost old_exp = record.expires; // [port, K3, I]
        // [port, K2, T3] `record.expires.or_else(|| self.record_ttl.map(|ttl| Instant::now() + ttl))` -> a `match`
        record.expires = match record.expires {
            Some(t) => Some(t),
            None => match self.record_ttl { Some(ttl) => Some(Instant::now() + ttl), None => None },
        };
        let quorum = quorum.eval(self.queries.config().replication_factor);
        let target = kbucket::Key::new(record.key.clone());
        let ghost log1 = self.glog@@; // [port, K3, I]
        let ghost t0 = self.kbuckets;
        let ghost v1 = self.node_view();
        let ghost p0 = self.queries;
        // [port, K3, I] the publication's clock reading (§1): the one the TTL `match` took, or, when the record has
        // its own deadline and the code reads no clock, the time of the action, unknown (`unread_now`)
        let ghost tq: nat = match (old_exp, self.record_ttl) {
            (None, Some(ttl)) => (crate::ports::kad::surface::views::time_of(record.expires.unwrap()) - crate::ports::kad::shims::web_time::dur_ticks(ttl)) as nat,
            _ => unread_now(log1),
        };
        let ghost rv = spec::Record { expires: crate::ports::kad::surface::views::deadline_view(record.expires), ..v1.store[kv] };
        let peers = self.kbuckets.closest_keys(&target);
        let ghost rem = peers.remaining();
        let context = PutRecordContext::Publish;
        let info = QueryInfo::PutRecord {
            context,
            record,
            quorum,
            phase: PutRecordPhase::GetClosestPeers,
        };
        proof {
            lemma_query_cfg(self.queries, gl::replay(peer_rank(self.local_peer_id), self.glog@@).queries /* [ghost-mirrors] gqueries_of(), field-wise: `peers` borrows the table */, self.gcfg@);
            assert(crate::ports::kad::shims::std_specs::into_iter_remaining::<kbucket::Key<PeerId>, _>(peers) == rem);
            assert(forall|i: int| 0 <= i < rem.len() ==> kbucket::honest_key(#[trigger] rem[i]));
        }
        // [port, K3, I] the result is bound so that the iterator's segments can be logged before returning
        let id = self.queries.add_iter_closest(target.clone(), peers, info);
        self.gnow = Ghost(tq); // [port, K3, I]
        let ghost cs = self.queries.pool()[id].cands();
        proof {
            lemma_seeds_of(rem, self.kbuckets);
            assert(seeds_ok(seeds_of(rem), cs, self.kbuckets));
        }
        let ghost seeds = choose|sq: Seq<spec::PeerId>| seeds_ok(sq, cs, self.kbuckets);
        proof {
            lemma_query_cfg(p0, self.gqueries_of(), self.gcfg@);
            // the start's guard, conjunct by conjunct
            assert(spec::quorum_ok(self.gcfg@, None, quorum.get() as nat));
            lemma_publish_guard(v1, rv, dl, tq, match self.record_ttl { Some(ttl) => crate::ports::kad::shims::web_time::dur_ticks(ttl), None => 0 });
        }
        proof { lemma_fresh_paths(self.queries.pool()[id]); } // [port, K7-2]
        self.log_new_query(Ghost(log1), Ghost(t0), Ghost(v1), Ghost(p0), Ghost(id),
            Ghost(spec::QueryKind::Put { record: rv, targets: None }), Ghost(quorum.get() as nat), Ghost(seeds)); // [port, K3, I]
        Ok(id)
    }

    /// Stores a record at specific peers, without storing it locally.
    ///
    /// The given [`Quorum`] is understood in the context of the total
    /// number of distinct peers given.
    ///
    /// If the record's expiration is `None`, the configured record TTL is used.
    ///
    /// > **Note**: This is not a regular Kademlia DHT operation. It needs to be
    /// > used to selectively update or store a record to specific peers
    /// > for the purpose of e.g. making sure these peers have the latest
    /// > "version" of a record or to "cache" a record at further peers
    /// > to increase the lookup success rate on the DHT for other peers.
    /// >
    /// > In particular, there is no automatic storing of records performed, and this
    /// > method must be used to ensure the standard Kademlia
    /// > procedure of "caching" (i.e. storing) a found record at the closest
    /// > node to the key that _did not_ return it.
    pub fn put_record_to<I>(&mut self, mut record: Record, peers: I, quorum: Quorum) -> (r: QueryId)
    where
        I: ExactSizeIterator<Item = PeerId>,
        requires // [port, K3] contract
            old(self).inv(),
        ensures self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            // [A24, KIO] no I/O: both records as they were
            crate::protocol::ghost_log_io::sent_same(old(self).sent_of(), self.sent_of()),
            crate::protocol::ghost_log_io::recvd_same(old(self).recvd_of(), self.recvd_of()),
            crate::ports::kad::surface::app::started_put(old(self).gid(), old(self).log_of(), self.log_of(), r, crate::ports::kad::surface::views::key_view(record.key), crate::ports::kad::surface::views::value_of(record.value@), true), // [IOMatch-app]
    {
        self.catch_up(); // [port, K3, I]
        // [fix, KAD-03] The quorum counts distinct destinations, as the query contacts each peer once: repeated peers
        // are dropped first, keeping the caller's order (upstream evaluated it over `peers.len()`, repeats included).
        let all: Vec<PeerId> = Vec::from_iter(peers); // [fix, KAD-03, T9-call] `peers.collect::<Vec<_>>()`
        let mut seen: FnvHashSet<PeerId> = FnvHashSet::default();
        let mut distinct: Vec<PeerId> = Vec::new();
        let mut i: usize = 0;
        proof {
            broadcast use crate::ports::kad::shims::libp2p_identity::axiom_peer_id_key_model,
                crate::ports::kad::shims::fnv::axiom_fnv_builds_valid_hashers;
            assert(vstd::std_specs::hash::obeys_key_model::<PeerId>());
            assert(vstd::std_specs::hash::builds_valid_hashers::<crate::ports::kad::shims::fnv::FnvBuildHasher>());
            assert(distinct@.to_set() =~= Set::<PeerId>::empty());
            assert(all@.take(0).to_set() =~= Set::<PeerId>::empty());
        }
        while i < all.len()
            invariant
                vstd::std_specs::hash::obeys_key_model::<PeerId>(),
                vstd::std_specs::hash::builds_valid_hashers::<crate::ports::kad::shims::fnv::FnvBuildHasher>(),
                i <= all@.len(), distinct@.no_duplicates(), seen@ == distinct@.to_set(),
                distinct@.to_set() == all@.take(i as int).to_set(),
            decreases all@.len() - i,
        {
            let peer = all[i];
            let ghost d0 = distinct@;
            if seen.insert(peer) {
                distinct.push(peer);
            }
            proof {
                assert(all@.take(i + 1) =~= all@.take(i as int).push(peer));
                all@.take(i as int).lemma_push_to_set_commute(peer);
                d0.lemma_push_to_set_commute(peer);
                if d0.contains(peer) { assert(d0.to_set().insert(peer) =~= d0.to_set()); }
            }
            i += 1;
        }
        let peers = distinct;
        let ghost ps = peers@;
        let quorum = if peers.len() > 0 {
            quorum.eval(NonZeroUsize::new(peers.len()).expect("> 0"))
        } else {
            // If no peers are given, we just let the query fail immediately
            // due to the fact that the quorum must be at least one, instead of
            // introducing a new kind of error.
            NonZeroUsize::new(1).expect("1 > 0")
        };
        // [port, K2, T3] `record.expires.or_else(|| self.record_ttl.map(|ttl| Instant::now() + ttl))` -> a `match`
        record.expires = match record.expires {
            Some(t) => Some(t),
            None => match self.record_ttl { Some(ttl) => Some(Instant::now() + ttl), None => None },
        };
        let context = PutRecordContext::Custom;
        // [port, K3, I] the record as the spec's: a record the application hands over, which the node originates
        // (failure-log #17)
        let ghost rv = record_view(record, (crate::ports::kad::surface::views::deadline_view(record.expires), 0nat));
        let ghost targets = ps.map_values(|p: PeerId| peer_rank(p)).to_set();
        let ghost log1 = self.glog@@;
        let ghost t0 = self.kbuckets;
        let ghost v1 = self.node_view();
        let ghost p0 = self.queries;
        let info = QueryInfo::PutRecord {
            context,
            record,
            quorum,
            phase: PutRecordPhase::PutRecord {
                success: Vec::new(),
                get_closest_peers_stats: QueryStats::empty(),
            },
        };
        proof { lemma_query_cfg(self.queries, self.gqueries_of(), self.gcfg@); }
        // [port, K3, I] the result is bound so that the start can be logged before returning
        proof { crate::ports::kad::shims::std_specs::axiom_vec_into_iter(peers); }
        let id = self.queries.add_fixed(peers, info);
        proof {
            assert(acks_of(self.queries.pool()[id].spec_info()) =~= Set::<spec::PeerId>::empty());
            lemma_targets_len(ps); // [fix, KAD-03] the destinations are distinct
            assert forall|p: PeerId| #[trigger] self.queries.pool()[id].members().contains(p) implies targets.contains(peer_rank(p)) by {
                assert(ps.to_set().contains(p));
                let i = choose|i: int| 0 <= i < ps.len() && ps[i] == p;
                assert(ps.map_values(|p: PeerId| peer_rank(p))[i] == peer_rank(p));
            }
        }
        proof { lemma_fresh_paths(self.queries.pool()[id]); } // [port, K7-2]
        self.log_new_query(Ghost(log1), Ghost(t0), Ghost(v1), Ghost(p0), Ghost(id),
            Ghost(spec::QueryKind::Put { record: rv, targets: Some(targets) }), Ghost(quorum.get() as nat),
            Ghost(Seq::<spec::PeerId>::empty())); // [port, K3, I]
        id
    }

    /// Removes the record with the given key from _local_ storage,
    /// if the local node is the publisher of the record.
    ///
    /// Has no effect if a record for the given key is stored locally but
    /// the local node is not a publisher of the record.
    ///
    /// This is a _local_ operation. However, it also has the effect that
    /// the record will no longer be periodically re-published, allowing the
    /// record to eventually expire throughout the DHT.
    pub fn remove_record(&mut self, key: &record::Key)
        requires old(self).inv(), // [port, K3] contract
        ensures self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            // [A24, KIO] no I/O: both records as they were
            crate::protocol::ghost_log_io::sent_same(old(self).sent_of(), self.sent_of()),
            crate::protocol::ghost_log_io::recvd_same(old(self).recvd_of(), self.recvd_of()),
            // [IOMatch-app] the record under the key is removed, or nothing changes
            crate::ports::kad::surface::app::removed_or_kept(old(self).gid(), old(self).log_of(), self.log_of(), crate::ports::kad::surface::views::key_view(*key)),
    {
        let ghost log0 = self.glog@@; // [port, K3, I]
        let ghost v0 = self.node_view();
        // [port, T3-edition] let chain (edition 2024) -> nested `if`, same evaluation order
        if let Some(r) = self.store.get(key) {
            if r.publisher.as_ref() == Some(self.kbuckets.local_key().preimage()) {
            self.store.remove(key);
            // [port, K3, I] one segment: RemoveLocal
            let ghost fs = seq![gl::Field::Store(self.node_view().store)];
            let ghost step = snode::Step::RemoveLocal { key: crate::ports::kad::surface::views::key_view(*key) };
            proof {
                assert(self.node_view().store =~= v0.store.remove(crate::ports::kad::surface::views::key_view(*key)));
                assert(fs.drop_last() =~= Seq::<gl::Field>::empty());
                assert(gl::apply_sets(v0, fs.drop_last()) == v0);
                assert(gl::apply_sets(v0, fs) == gl::apply_set(v0, fs.last()));
                assert(self.node_view().providers =~= v0.providers);
                assert(self.node_view().provided =~= v0.provided);
                assert(self.node_view() == gl::apply_sets(v0, fs));
                gl::lemma_local_seg(self.gcfg@, self.gid(), log0, self.gnow@, fs, step);
            }
            let ghost g0 = self.grec_of(); // [ghost-mirrors] the provenance the segment's store was read with
            proof { let gl_to = gl::local_seg(log0, self.gnow@, fs, step); let gl_c = self.gcfg@; let gl_id = self.gid(); glog_to(self.glog.borrow_mut(), gl_c, gl_id, gl_to); } // [A21]
            proof {
                lemma_grec_of(*self, g0);
                assert(self.node_view().store =~= v0.store.remove(crate::ports::kad::surface::views::key_view(*key)));
                assert(self.node_view().providers =~= v0.providers);
                assert(self.node_view().provided =~= v0.provided);
                assert(self.node_view() == gl::apply_sets(v0, fs));
            }
            }
        }
    }

    /// Gets a mutable reference to the record store.
    #[verifier::external] // [port, K2] not yet verified
    pub fn store_mut(&mut self) -> &mut TStore {
        &mut self.store
    }

    /// Bootstraps the local node to join the DHT.
    ///
    /// Bootstrapping is a multi-step operation that starts with a lookup of the local node's
    /// own ID in the DHT. This introduces the local node to the other nodes
    /// in the DHT and populates its routing table with the closest neighbours.
    ///
    /// Subsequently, all buckets farther from the bucket of the closest neighbour are
    /// refreshed by initiating an additional bootstrapping query for each such
    /// bucket with random keys.
    ///
    /// Returns `Ok` if bootstrapping has been initiated with a self-lookup, providing the
    /// `QueryId` for the entire bootstrapping process. The progress of bootstrapping is
    /// reported via [`Event::OutboundQueryProgressed`] with `result` [`QueryResult::Bootstrap`]
    /// events, with one such event per bootstrapping query.
    ///
    /// Returns `Err` if bootstrapping is impossible due an empty routing table.
    ///
    /// > **Note**: Bootstrapping requires at least one node of the DHT to be known.
    /// > See [`Behaviour::add_address`].
    ///
    /// > **Note**: Bootstrap does not require to be called manually. It is periodically
    /// > invoked at regular intervals based on the configured `periodic_bootstrap_interval` (see
    /// > [`Config::set_periodic_bootstrap_interval`] for details) and it is also automatically
    /// > invoked
    /// > when a new peer is inserted in the routing table.
    /// > This parameter is used to call [`Behaviour::bootstrap`] periodically and automatically
    /// > to ensure a healthy routing table.
    #[verifier::spinoff_prover] // [port, K7-1] a separate solver
    pub fn bootstrap(&mut self) -> (r: Result<QueryId, NoKnownPeers>)
        requires old(self).inv(), // [port, K7-1] contract (coupling.md §15 B2)
        ensures self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            // [A24, KIO] no I/O: both records as they were
            crate::protocol::ghost_log_io::sent_same(old(self).sent_of(), self.sent_of()),
            crate::protocol::ghost_log_io::recvd_same(old(self).recvd_of(), self.recvd_of()),
            // [IOMatch-app] a lookup of the node's own key, or no known peer and nothing started
            r matches Ok(q) ==> crate::ports::kad::surface::app::started(old(self).gid(), old(self).log_of(), self.log_of(), q, spec::QueryKind::FindNode { key: old(self).own_key(), count: 20 }),
            r is Err ==> crate::ports::kad::surface::app::none_started(old(self).gid(), old(self).log_of(), self.log_of()),
    {
        self.catch_up(); // [port, K7-1, I]
        let local_key = *self.kbuckets.local_key();
        let info = QueryInfo::Bootstrap {
            peer: *local_key.preimage(),
            remaining: None,
            step: ProgressStep::first(),
        };
        let ghost log1 = self.glog@@; // [port, K7-1, I]
        let ghost t0 = self.kbuckets;
        let ghost v1 = self.node_view();
        let ghost p0 = self.queries;
        let ghost b1 = *self;
        // [port, K7-1, T9-call] `.collect::<Vec<_>>()` -> the forward `collect_vec`
        let peers = crate::ports::kad::shims::std_specs::collect_vec(self.kbuckets.closest_keys(&local_key));
        let ghost rem = peers@;
        if peers.is_empty() {
            proof { b1.lemma_walked_inv(self); }
            let ghost st0 = self.bootstrap_status;
            self.bootstrap_status.reset_timers();
            proof { lemma_boot_ok(self.queries, st0, self.queries, self.bootstrap_status); }
            Err(NoKnownPeers())
        } else {
            let ghost st0 = self.bootstrap_status;
            self.bootstrap_status.on_started();
            proof {
                lemma_boot_started(self.queries, st0, self.bootstrap_status);
                lemma_query_cfg(self.queries, self.gqueries_of(), self.gcfg@);
                lemma_seeds_of(rem, self.kbuckets);
                crate::ports::kad::shims::std_specs::axiom_vec_into_iter(peers);
            }
            let ghost st1 = self.bootstrap_status;
            let id = self.queries.add_iter_closest(local_key, peers, info);
            // [port, K7-1, I] the lookup's start: `StartQuery(FindNode)` for the node's own key, and its seeds
            let ghost cs = self.queries.pool()[id].cands();
            let ghost kv = crate::ports::kad::surface::views::key_of_kb(kbucket::into_kb(local_key));
            proof {
                assert(seeds_ok(seeds_of(rem), cs, self.kbuckets));
                reveal(table_inv); // KG16: the replication parameter is `K_VALUE`
                kbucket::axiom_into_kb_key(local_key);
                kbucket::axiom_honest_key(local_key);
                p0.lemma_wf_ids();
                lemma_boot_back(p0, st1, self.queries, self.bootstrap_status, id);
            }
            let ghost seeds = choose|sq: Seq<spec::PeerId>| seeds_ok(sq, cs, self.kbuckets);
            proof { lemma_fresh_paths(self.queries.pool()[id]); } // [port, K7-2]
            self.log_new_query(Ghost(log1), Ghost(t0), Ghost(v1), Ghost(p0), Ghost(id),
                Ghost(spec::QueryKind::FindNode { key: kv, count: 20 }), Ghost(0), Ghost(seeds));
            Ok(id)
        }
    }

    /// Establishes the local node as a provider of a value for the given key.
    ///
    /// This operation publishes a provider record with the given key and
    /// identity of the local node to the peers closest to the key, thus establishing
    /// the local node as a provider.
    ///
    /// Returns `Ok` if a provider record has been stored locally, providing the
    /// `QueryId` of the initial query that announces the local node as a provider.
    ///
    /// The publication of the provider records is periodically repeated as per the
    /// configured interval, to renew the expiry and account for changes to the DHT
    /// topology. A provider record may be removed from local storage and
    /// thus no longer re-published by calling [`Behaviour::stop_providing`].
    ///
    /// In contrast to the standard Kademlia push-based model for content distribution
    /// implemented by [`Behaviour::put_record`], the provider API implements a
    /// pull-based model that may be used in addition or as an alternative.
    /// The means by which the actual value is obtained from a provider is out of scope
    /// of the libp2p Kademlia provider API.
    ///
    /// The results of the (repeated) provider announcements sent by this node are
    /// reported via [`Event::OutboundQueryProgressed`] with `result`
    /// [`QueryResult::StartProviding`].
    #[verifier::spinoff_prover] // [port, K3] a separate solver: the proof is near the limit in the module's shared one
    pub fn start_providing(&mut self, key: record::Key) -> (res: Result<QueryId, store::Error>)
        requires old(self).inv(), // [port, K3] contract
        ensures self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            // [A24, KIO] no I/O: both records as they were
            crate::protocol::ghost_log_io::sent_same(old(self).sent_of(), self.sent_of()),
            crate::protocol::ghost_log_io::recvd_same(old(self).recvd_of(), self.recvd_of()),
            // [IOMatch-app] the node provides the key and looks up its closest peers, or the store refused and nothing started
            res matches Ok(q) ==> crate::ports::kad::surface::app::started(old(self).gid(), old(self).log_of(), self.log_of(), q, spec::QueryKind::FindNode { key: crate::ports::kad::surface::views::key_view(key), count: old(self).cfg_of().replication })
                && gl::replay(old(self).gid(), self.log_of()).provided.contains_key(crate::ports::kad::surface::views::key_view(key)),
            res is Err ==> crate::ports::kad::surface::app::none_started(old(self).gid(), old(self).log_of(), self.log_of()),
    {
        self.catch_up(); // [port, K3, I]
        let ghost log0 = self.glog@@;
        let ghost v0 = self.node_view();
        // Note: We store our own provider records locally without local addresses
        // to avoid redundant storage and outdated addresses. Instead these are
        // acquired on demand when returning a `ProviderRecord` for the local node.
        let local_addrs = Vec::new();
        let record = ProviderRecord::new(
            key.clone(),
            *self.kbuckets.local_key().preimage(),
            local_addrs,
        );
        let ghost rec = record;
        let ghost kv = crate::ports::kad::surface::views::key_view(rec.key);
        let ghost pv0 = self.store.providers_view();
        // [port, K3, I] `self.store.add_provider(record)?` -> the same call and early return as a `match`,
        // so that the error path can close its segment (RejectProviding)
        match self.store.add_provider(record) {
            Ok(()) => {}
            Err(e) => {
                let ghost fs = seq![gl::Field::Outputs(self.goutputs().push(spec::Output::ProvideErr { key: kv }))];
                let ghost step = snode::Step::RejectProviding { key: kv };
                proof {
                    assert(fs.drop_last() =~= Seq::<gl::Field>::empty());
                    assert(gl::apply_sets(v0, fs.drop_last()) == v0);
                    assert(gl::apply_sets(v0, fs) == gl::apply_set(v0, fs.last()));
                    // [H] the view before the segment is v0; the segment appends the report to its outputs
                    assert(self.goutputs() == v0.outputs);
                    assert(gl::apply_sets(v0, fs) == (snode::Node { outputs: v0.outputs.push(spec::Output::ProvideErr { key: kv }), ..v0 }));
                    gl::lemma_local_seg(self.gcfg@, self.gid(), log0, self.gnow@, fs, step);
                }
                proof { let gl_to = gl::local_seg(log0, self.gnow@, fs, step); let gl_c = self.gcfg@; let gl_id = self.gid(); glog_to(self.glog.borrow_mut(), gl_c, gl_id, gl_to); } // [A21]
                return Err(e);
            }
        }
        // [port, K3, I] one segment: StartProviding (the publication's lookup is K3-6's)
        let ghost addrs = crate::ports::kad::surface::views::addrs_view(rec.addresses@);
        let ghost fs = seq![gl::Field::Provided(self.node_view().provided), gl::Field::Providers(self.node_view().providers),
            gl::Field::Outputs(self.goutputs().push(spec::Output::ProvideOk { key: kv }))];
        let ghost step = snode::Step::StartProviding { key: kv, addrs };
        proof {
            assert(fs.drop_last().drop_last().drop_last() =~= Seq::<gl::Field>::empty());
            assert(self.node_view().store =~= v0.store);
            // the store's contract: the own record is kept on success ([fix, KAD-07]; KG12 before, failure-log #2)
            assert(self.store.providers_view() == pv0.insert((kv, self.gid()), rec));
            lemma_own_insert(pv0, self.gid(), kv, self.gid(), rec);
            {
                let id = self.gid();
                let pv1 = self.store.providers_view();
                let ent = spec::ProviderEntry { expires: None, addrs };
                assert(crate::ports::kad::surface::views::provider_view(rec) == ent);
                assert(self.node_view().providers =~= v0.providers.insert((kv, id), ent));
                assert(self.node_view().provided =~= v0.provided.insert(kv, addrs)) by {
                    assert forall|k: spec::Key| #[trigger] self.node_view().provided.contains_key(k) <==> v0.provided.insert(kv, addrs).contains_key(k) by {
                        if pv1.contains_key((k, id)) { assert(pv1.dom().filter(|kp: (spec::Key, spec::PeerId)| kp.1 == id).contains((k, id))); }
                        if pv0.contains_key((k, id)) { assert(pv0.dom().filter(|kp: (spec::Key, spec::PeerId)| kp.1 == id).contains((k, id)));
                            assert(pv1.dom().filter(|kp: (spec::Key, spec::PeerId)| kp.1 == id).contains((k, id))); }
                        if k == kv { assert(pv1.dom().filter(|kp: (spec::Key, spec::PeerId)| kp.1 == id).contains((kv, id))); }
                    }
                }
                let s1 = gl::apply_set(v0, fs[0]);
                let s2 = gl::apply_set(s1, fs[1]);
                assert(fs.drop_last().drop_last() =~= seq![fs[0]]);
                assert(fs.drop_last() =~= seq![fs[0], fs[1]]);
                assert(seq![fs[0]].drop_last() =~= Seq::<gl::Field>::empty());
                assert(gl::apply_sets(v0, seq![fs[0]].drop_last()) == v0);
                assert(gl::apply_sets(v0, seq![fs[0]]) == s1);
                assert(gl::apply_sets(v0, fs.drop_last().drop_last()) == s1);
                assert(gl::apply_sets(v0, fs.drop_last()) == s2);
                assert(gl::apply_sets(v0, fs) == gl::apply_set(s2, fs[2]));
                assert(snode::node_step(self.gcfg@, self.gnow@, v0, gl::apply_sets(v0, fs), None, Set::<spec::Packet>::empty(), step));
            }
            gl::lemma_local_seg(self.gcfg@, self.gid(), log0, self.gnow@, fs, step);
        }
        proof { let gl_to = gl::local_seg(log0, self.gnow@, fs, step); let gl_c = self.gcfg@; let gl_id = self.gid(); glog_to(self.glog.borrow_mut(), gl_c, gl_id, gl_to); } // [A21]
        let target = kbucket::Key::new(key.clone());
        let ghost log1 = self.glog@@; // [port, K3, I]
        let ghost t0 = self.kbuckets;
        let ghost v1 = self.node_view();
        let ghost p0 = self.queries;
        let peers = self.kbuckets.closest_keys(&target);
        let ghost rem = peers.remaining();
        let context = AddProviderContext::Publish;
        let info = QueryInfo::AddProvider {
            context,
            key,
            phase: AddProviderPhase::GetClosestPeers,
        };
        proof {
            lemma_query_cfg(self.queries, gl::replay(peer_rank(self.local_peer_id), self.glog@@).queries /* [ghost-mirrors] gqueries_of(), field-wise: `peers` borrows the table */, self.gcfg@);
            assert(crate::ports::kad::shims::std_specs::into_iter_remaining::<kbucket::Key<PeerId>, _>(peers) == rem);
            assert(forall|i: int| 0 <= i < rem.len() ==> kbucket::honest_key(#[trigger] rem[i]));
        }
        let id = self.queries.add_iter_closest(target.clone(), peers, info);
        // [port, K3, I] the publication's lookup: `StartQuery(FindNode)` and its seeds
        let ghost cs = self.queries.pool()[id].cands();
        proof {
            lemma_seeds_of(rem, self.kbuckets);
            assert(seeds_ok(seeds_of(rem), cs, self.kbuckets));
        }
        let ghost seeds = choose|sq: Seq<spec::PeerId>| seeds_ok(sq, cs, self.kbuckets);
        proof { lemma_fresh_paths(self.queries.pool()[id]); } // [port, K7-2]
        self.log_new_query(Ghost(log1), Ghost(t0), Ghost(v1), Ghost(p0), Ghost(id),
            Ghost(spec::QueryKind::FindNode { key: kv, count: self.gcfg@.replication }), Ghost(0), Ghost(seeds));
        Ok(id)
    }

    /// Stops the local node from announcing that it is a provider for the given key.
    ///
    /// This is a local operation. The local node will still be considered as a
    /// provider for the key by other nodes until these provider records expire.
    pub fn stop_providing(&mut self, key: &record::Key)
        requires // [port, K3] contract
            old(self).inv(),
        ensures self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            // [A24, KIO] no I/O: both records as they were
            crate::protocol::ghost_log_io::sent_same(old(self).sent_of(), self.sent_of()),
            crate::protocol::ghost_log_io::recvd_same(old(self).recvd_of(), self.recvd_of()),
            !gl::replay(old(self).gid(), self.log_of()).provided.contains_key(crate::ports::kad::surface::views::key_view(*key)), // [IOMatch-app] the node no longer provides the key
    {
        let ghost log0 = self.glog@@; // [port, K3, I]
        let ghost v0 = self.node_view();
        self.store
            .remove_provider(key, self.kbuckets.local_key().preimage());
        // [port, K3, I] one segment: StopProviding
        let ghost kv = crate::ports::kad::surface::views::key_view(*key);
        let ghost fs = seq![gl::Field::Provided(self.node_view().provided), gl::Field::Providers(self.node_view().providers)];
        let ghost step = snode::Step::StopProviding { key: kv };
        proof {
            let id = self.gid();
            assert(self.node_view().providers =~= v0.providers.remove((kv, id)));
            assert(self.node_view().provided =~= v0.provided.remove(kv)) by {
                let pv0 = old(self).store.providers_view();
                let pv1 = self.store.providers_view();
                assert forall|k: spec::Key| #[trigger] self.node_view().provided.contains_key(k) <==> v0.provided.remove(kv).contains_key(k) by {
                    if pv1.contains_key((k, id)) { assert(pv1.dom().filter(|kp: (spec::Key, spec::PeerId)| kp.1 == id).contains((k, id))); }
                    if pv0.contains_key((k, id)) && k != kv { assert(pv1.dom().filter(|kp: (spec::Key, spec::PeerId)| kp.1 == id).contains((k, id))); }
                    if pv0.contains_key((k, id)) { assert(pv0.dom().filter(|kp: (spec::Key, spec::PeerId)| kp.1 == id).contains((k, id))); }
                }
            }
            assert(fs.drop_last().drop_last() =~= Seq::<gl::Field>::empty());
            assert(gl::apply_sets(v0, fs.drop_last().drop_last()) == v0);
            assert(gl::apply_sets(v0, fs.drop_last()) == gl::apply_set(v0, fs.drop_last().last()));
            assert(gl::apply_sets(v0, fs) == gl::apply_set(gl::apply_sets(v0, fs.drop_last()), fs.last()));
            assert(self.node_view().store =~= v0.store);
            assert(self.node_view() == gl::apply_sets(v0, fs));
            gl::lemma_local_seg(self.gcfg@, self.gid(), log0, self.gnow@, fs, step);
            lemma_own_remove(old(self).store.providers_view(), id, (kv, id));
        }
        proof { let gl_to = gl::local_seg(log0, self.gnow@, fs, step); let gl_c = self.gcfg@; let gl_id = self.gid(); glog_to(self.glog.borrow_mut(), gl_c, gl_id, gl_to); } // [A21]
    }

    /// Performs a lookup for providers of a value to the given key.
    ///
    /// The result of this operation is delivered in a
    /// reported via [`Event::OutboundQueryProgressed`] with `result` [`QueryResult::GetProviders`].
    pub fn get_providers(&mut self, key: record::Key) -> (r: QueryId)
        requires old(self).inv(), // [port, K3] contract
        ensures self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            // [A24, KIO] no I/O: both records as they were
            crate::protocol::ghost_log_io::sent_same(old(self).sent_of(), self.sent_of()),
            crate::protocol::ghost_log_io::recvd_same(old(self).recvd_of(), self.recvd_of()),
            crate::ports::kad::surface::app::started(old(self).gid(), old(self).log_of(), self.log_of(), r, spec::QueryKind::GetProviders { key: crate::ports::kad::surface::views::key_view(key) }), // [IOMatch-app]
    {
        self.catch_up(); // [port, K3, I]
        let ghost kv = crate::ports::kad::surface::views::key_view(key);
        // [port, K3, T3] `self.store.providers(&key).into_iter().filter(|p| ..).map(|p| p.provider).collect()` -> a loop
        // over the copies, in order: per record the same clock reading, the same removal when it has expired, the same
        // insertion of its provider when it has not
        let ps = self.store.providers(&key);
        let mut providers: HashSet<PeerId> = HashSet::new();
        let mut i: usize = 0;
        proof {
            broadcast use crate::ports::kad::shims::libp2p_identity::axiom_peer_id_key_model,
                vstd::std_specs::hash::axiom_random_state_builds_valid_hashers;
            assert(vstd::std_specs::hash::obeys_key_model::<PeerId>());
            assert(vstd::std_specs::hash::builds_valid_hashers::<std::hash::RandomState>());
        }
        while i < ps.len()
            invariant
                self.gsent == old(self).gsent, self.grecvd == old(self).grecvd, // [A24, KIO] no I/O in the loop
                self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), 0 <= i <= ps.len(), kv == crate::ports::kad::surface::views::key_view(key),
                self.queries == old(self).queries, self.local_peer_id == old(self).local_peer_id, // [IOMatch-app] the query the call starts is the next one at entry
                vstd::std_specs::hash::obeys_key_model::<PeerId>(),
                vstd::std_specs::hash::builds_valid_hashers::<std::hash::RandomState>(),
                self.gtab@ == self.kbuckets,
                ps@.map_values(|p: ProviderRecord| peer_rank(p.provider)).no_duplicates(),
                forall|j: int| i <= j < ps@.len() ==> self.store.providers_view().contains_key((kv, peer_rank((#[trigger] ps@[j]).provider)))
                    && self.store.providers_view()[(kv, peer_rank(ps@[j].provider))] == ps@[j],
                forall|p: PeerId| #[trigger] providers@.contains(p) ==> self.store.providers_view().contains_key((kv, peer_rank(p))),
                forall|p: PeerId| #[trigger] providers@.contains(p) ==> exists|j: int| 0 <= j < i && (#[trigger] ps@[j]).provider == p,
            decreases ps.len() - i,
        {
            let p = &ps[i];
            // [port, K3, I] the reading is bound so that ghost code can name it (same evaluation order)
            let now = Instant::now();
            if p.is_expired(now) {
                let ghost b0 = *self;
                self.store.remove_provider(&key, &p.provider);
                proof {
                    assert forall|j: int| i < j < ps@.len() implies peer_rank((#[trigger] ps@[j]).provider) != peer_rank(ps@[i as int].provider) by {
                        assert(ps@.map_values(|p: ProviderRecord| peer_rank(p.provider))[j] == peer_rank(ps@[j].provider));
                        assert(ps@.map_values(|p: ProviderRecord| peer_rank(p.provider))[i as int] == peer_rank(ps@[i as int].provider));
                    }
                }
                self.log_expire_provider(Ghost(b0), Ghost(kv), Ghost(peer_rank(p.provider)), Ghost(now));
                proof {
                    assert forall|p2: PeerId| #[trigger] providers@.contains(p2) implies self.store.providers_view().contains_key((kv, peer_rank(p2))) by {
                        assert(b0.store.providers_view().contains_key((kv, peer_rank(p2))));
                        // a provider kept earlier is not this one: each provider is listed once
                        let j = choose|j: int| 0 <= j < i && (#[trigger] ps@[j]).provider == p2;
                        assert(ps@.map_values(|p: ProviderRecord| peer_rank(p.provider))[j] == peer_rank(ps@[j].provider));
                        assert(ps@.map_values(|p: ProviderRecord| peer_rank(p.provider))[i as int] == peer_rank(ps@[i as int].provider));
                    }
                }
            } else {
                providers.insert(p.provider);
            }
            i += 1;
        }

        let step = ProgressStep::first();

        let info = QueryInfo::GetProviders {
            key: key.clone(),
            providers_found: providers.len(),
            step: if providers.is_empty() {
                step
            } else {
                step.next()
            },
        };

        let target = kbucket::Key::new(key.clone());
        let ghost log1 = self.glog@@; // [port, K3, I]
        let ghost t0 = self.kbuckets;
        let ghost v1 = self.node_view();
        let ghost p0 = self.queries;
        let peers = self.kbuckets.closest_keys(&target);
        let ghost rem = peers.remaining();
        proof {
            lemma_query_cfg(self.queries, gl::replay(peer_rank(self.local_peer_id), self.glog@@).queries /* [ghost-mirrors] gqueries_of(), field-wise: `peers` borrows the table */, self.gcfg@);
            assert(crate::ports::kad::shims::std_specs::into_iter_remaining::<kbucket::Key<PeerId>, _>(peers) == rem);
            assert(forall|i: int| 0 <= i < rem.len() ==> kbucket::honest_key(#[trigger] rem[i]));
        }
        let id = self.queries.add_iter_closest(target.clone(), peers, info);
        // [port, K3, I] the lookup's start: `StartQuery(GetProviders)` and its seeds
        let ghost cs = self.queries.pool()[id].cands();
        proof {
            lemma_seeds_of(rem, self.kbuckets);
            assert(seeds_ok(seeds_of(rem), cs, self.kbuckets));
        }
        let ghost seeds = choose|sq: Seq<spec::PeerId>| seeds_ok(sq, cs, self.kbuckets);
        proof { lemma_fresh_paths(self.queries.pool()[id]); } // [port, K7-2]
        self.log_new_query(Ghost(log1), Ghost(t0), Ghost(v1), Ghost(p0), Ghost(id),
            Ghost(spec::QueryKind::GetProviders { key: kv }), Ghost(0), Ghost(seeds));
        let ghost vq = self.node_view().queries; // [IOMatch-app] the query started, as the spec reads it

        // No queries were actually done for the results yet.
        let stats = QueryStats::empty();

        if !providers.is_empty() {
            // [port, K3, I] one segment: the local hit (`ReportLocalProviders`, failure-log #19)
            let ghost log2 = self.glog@@;
            let ghost pset = providers@.map(|p: PeerId| peer_rank(p));
            proof {
                assert forall|x: spec::PeerId| #[trigger] pset.contains(x) implies gl::replay(self.gid(), log2).providers.contains_key((kv, x)) by {
                    let p = choose|p: PeerId| #[trigger] providers@.contains(p) && peer_rank(p) == x;
                    assert(self.store.providers_view().contains_key((kv, peer_rank(p))));
                }
                crate::ports::kad::query_log::lemma_local_providers_log(self.gcfg@, self.gid(), log2, id.idx(), kv, pset, self.gnow@);
            }
            proof { let gl_to = crate::ports::kad::query_log::local_providers_log(self.gid(), log2, id.idx(), pset, self.gnow@); let gl_c = self.gcfg@; let gl_id = self.gid(); glog_to(self.glog.borrow_mut(), gl_c, gl_id, gl_to); } // [A21]
            proof {
                let v2 = gl::replay(self.gid(), log2);
                assert(self.node_view().store =~= v2.store);
                assert(self.node_view().providers =~= v2.providers);
                assert(self.node_view().provided =~= v2.provided);
            }
            let ghost qb = self.queued_events@;
            let ghost gev = Event::OutboundQueryProgressed { id, result: QueryResult::GetProviders(Ok(GetProvidersOk::FoundProviders { key, providers })), step, stats };
            self.queued_events
                .push_back(ToSwarm::GenerateEvent(Event::OutboundQueryProgressed {
                    id,
                    result: QueryResult::GetProviders(Ok(GetProvidersOk::FoundProviders {
                        key,
                        providers,
                    })),
                    step,
                    stats,
                }));
            proof { // [outputs, K3-10] the event is the segment's output: the providers found in the node's own store
                let v2 = gl::replay(self.gid(), log2);
                let o = spec::Output::ProvidersLocal { query: id.idx(), providers: pset };
                crate::ports::kad::surface::outputs::lemma_local_seg_write(log2, self.gnow@, seq![gl::Field::Outputs(v2.outputs.push(o))],
                    snode::Step::ReportLocalProviders { query: id.idx(), providers: pset }, 0);
                assert(crate::ports::kad::surface::outputs::recorded(self.glog@@, log2.len() as int + 1) == Some(o));
                crate::ports::kad::surface::outputs::lemma_event_ok_witness(gev, self.glog@@, log2.len() as int + 1, o);
                lemma_queue_extend(qb, self.queued_events@, self.gid(), self.glog@@, self.glog@@);
            }
        }
        proof { // [IOMatch-app] the local report leaves the queries; the log reads as the node
            assert(self.node_view().queries == vq);
            assert(gl::replay(self.gid(), self.glog@@) == self.node_view());
            assert(vq.contains_key(id.idx()) && vq[id.idx()].kind == (spec::QueryKind::GetProviders { key: kv }));
        }
        id
    }

    /// Set the [`Mode`] in which we should operate.
    ///
    /// By default, we are in [`Mode::Client`] and will swap into [`Mode::Server`] as soon as we
    /// have a confirmed, external address via [`FromSwarm::ExternalAddrConfirmed`].
    ///
    /// Setting a mode via this function disables this automatic behaviour and unconditionally
    /// operates in the specified mode. To reactivate the automatic configuration, pass [`None`]
    /// instead.
    #[verifier::external] // [port, K2] not yet verified
    pub fn set_mode(&mut self, mode: Option<Mode>) {
        match mode {
            Some(mode) => {
                self.mode = mode;
                self.auto_mode = false;
                self.reconfigure_mode();
            }
            None => {
                self.auto_mode = true;
                self.determine_mode_from_external_addresses();
            }
        }

        if let Some(waker) = self.no_events_waker.take() {
            waker.wake();
        }
    }

    /// Get the [`Mode`] in which the DHT is currently operating.
    #[verifier::external] // [port, K2] not yet verified
    pub fn mode(&self) -> Mode {
        self.mode
    }

    #[verifier::external] // [port, K2] not yet verified
    fn reconfigure_mode(&mut self) {
        if self.connections.is_empty() {
            return;
        }

        let num_connections = self.connections.len();

        crate::ports::kad::shims::tracing::debug!(
            "Re-configuring {} established connection{}",
            num_connections,
            if num_connections > 1 { "s" } else { "" }
        );

        self.queued_events
            .extend(
                self.connections
                    .iter()
                    .map(|(conn_id, peer_id)| ToSwarm::NotifyHandler {
                        peer_id: *peer_id,
                        handler: NotifyHandler::One(*conn_id),
                        event: HandlerIn::ReconfigureMode {
                            new_mode: self.mode,
                        },
                    }),
            );
    }

    #[verifier::external_body] // [port, K3-4b] trusted for what it states: the node's own mode and the events announcing it
    fn determine_mode_from_external_addresses(&mut self)
        ensures
            *self == (Behaviour { mode: self.mode, queued_events: self.queued_events, ..*old(self) }),
            // [outputs] it only appends to the queue, and nothing for the wire: `ModeChanged` for the application and
            // `ReconfigureMode` for the handlers (`reconfigure_mode`)
            self.queued_events@.len() >= old(self).queued_events@.len(),
            forall|i: int| 0 <= i < old(self).queued_events@.len() ==> #[trigger] self.queued_events@[i] == old(self).queued_events@[i],
            forall|i: int| old(self).queued_events@.len() <= i < self.queued_events@.len()
                ==> !crate::ports::kad::surface::transport::carries_message(#[trigger] self.queued_events@[i])
                    && (self.queued_events@[i] matches ToSwarm::GenerateEvent(e) ==> e is ModeChanged), // [K3-10] the mode change
    {
        let old_mode = self.mode;

        self.mode = match (self.external_addresses.as_slice(), self.mode) {
            ([], Mode::Server) => {
                crate::ports::kad::shims::tracing::debug!(
                    "Switching to client-mode because we no longer have any confirmed external addresses"
                );

                Mode::Client
            }
            ([], Mode::Client) => {
                // Previously client-mode, now also client-mode because no external addresses.

                Mode::Client
            }
            (confirmed_external_addresses, Mode::Client) => {
                if crate::ports::kad::shims::tracing::enabled!(Level::DEBUG) {
                    let confirmed_external_addresses =
                        to_comma_separated_list(confirmed_external_addresses);

                    crate::ports::kad::shims::tracing::debug!(
                        "Switching to server-mode assuming that one of [{confirmed_external_addresses}] is externally reachable"
                    );
                }

                Mode::Server
            }
            (confirmed_external_addresses, Mode::Server) => {
                debug_assert!(
                    !confirmed_external_addresses.is_empty(),
                    "Previous match arm handled empty list"
                );

                // Previously, server-mode, now also server-mode because > 1 external address.
                //  Don't log anything to avoid spam.
                Mode::Server
            }
        };

        self.reconfigure_mode();

        if old_mode != self.mode {
            self.queued_events
                .push_back(ToSwarm::GenerateEvent(Event::ModeChanged {
                    new_mode: self.mode,
                }));
        }
    }

    /// Processes discovered peers from a successful request in an iterative `Query`.
    #[verifier::external] // [port, K3-5, T13-shell] generic over the iterator: the body is `discovered_k3`, in `verus!`
    fn discovered<'a, I>(&'a mut self, query_id: &QueryId, source: &PeerId, peers: I)
    where
        I: Iterator<Item = &'a KadPeer> + Clone,
    {
        let peers: Vec<&KadPeer> = peers.collect();
        let candidates = peers.len(); // [fix, KAD-16] all of them
        self.discovered_k3(query_id, source, peers, candidates);
    }

    /// [port, K3-5, T13-shell] The body of `discovered` over the reported peers, collected. [T3] The filtered iterator,
    /// walked twice (the addresses, then `on_success`), becomes one loop that files the addresses and collects the
    /// other peers, in the same order. [fix, KAD-16] Only the first `candidates` peers become lookup candidates; the
    /// addresses of all are filed, so a GET_PROVIDERS reply's providers stay dialable while the query runs.
    fn discovered_k3(&mut self, query_id: &QueryId, source: &PeerId, peers: Vec<&KadPeer>, candidates: usize) -> (r: bool)
        requires
            old(self).queries.wf(),
            old(self).kbuckets.spec_local_key().spec_preimage() == old(self).local_peer_id,
            candidates <= peers@.len(), // [fix, KAD-16]
        ensures
            *self == (Behaviour { queries: self.queries, ..*old(self) }),
            Self::learnt(old(self).queries, self.queries, *query_id, *source,
                reported(peers@.take(candidates as int), old(self).local_peer_id)), // [fix, KAD-16] the candidates
            // [fix, KAD-18] whether the query took the reply
            r == (old(self).queries.pool().contains_key(*query_id)
                && crate::ports::kad::query::takes(old(self).queries.pool()[*query_id], peer_rank(*source))),
    {
        let local_id = self.kbuckets.local_key().preimage();
        let ghost me = self.local_peer_id;
        let ghost p0 = self.queries;
        let ghost pc = peers@.take(candidates as int); // [fix, KAD-16]
        proof { p0.lemma_wf_ids(); }
        if let Some(query) = self.queries.get_mut(query_id) {
            crate::ports::kad::shims::tracing::trace!(peer=%source, query=?query_id, "Request to peer in query succeeded");
            let ghost q0 = *query;
            let mut others: Vec<PeerId> = Vec::new(); // [port, K3-5, T3]
            let mut i: usize = 0;
            while i < peers.len()
                invariant
                    i <= peers@.len(), *local_id == me, candidates <= peers@.len(), pc == peers@.take(candidates as int),
                    query.peers.peer_iter == q0.peers.peer_iter, query.info == q0.info, query.id == q0.id,
                    forall|x: spec::PeerId| #[trigger] ranks(others@).contains(x)
                        <==> exists|j: int| 0 <= j < i && j < candidates && #[trigger] peer_rank(peers@[j].node_id) == x
                            && peers@[j].node_id != me,
                decreases peers@.len() - i,
            {
                let peer = peers[i];
                if &peer.node_id != local_id {
                    crate::ports::kad::shims::tracing::trace!(
                        ?peer,
                        %source,
                        query=?query_id,
                        "Peer reported by source in query"
                    );
                    // [port, K3-5, T9-call] `peer.multiaddrs.iter().cloned().collect()` and the map's `insert` -> forwards
                    let addrs = crate::ports::kad::shims::std_specs::addrs_collect_k3(&peer.multiaddrs);
                    crate::ports::kad::shims::std_specs::addrs_insert_k3(&mut query.peers.addresses, peer.node_id, addrs);
                    if i < candidates { // [fix, KAD-16] a candidate
                        let ghost o0 = others@;
                        others.push(peer.node_id);
                        proof {
                            broadcast use crate::ports::kad::shims::libp2p_identity::axiom_peer_bytes_injective;
                            let r0 = ranks(o0);
                            let r1 = ranks(others@);
                            assert(r1 =~= r0.push(peer_rank(peer.node_id)));
                            assert(peers@[i as int].node_id != me);
                            assert forall|x: spec::PeerId| #[trigger] r1.contains(x)
                                <==> exists|j: int| 0 <= j < i + 1 && j < candidates && #[trigger] peer_rank(peers@[j].node_id) == x
                                    && peers@[j].node_id != me by {
                                if r1.contains(x) {
                                    let k = choose|k: int| 0 <= k < r1.len() && r1[k] == x;
                                    if k < r0.len() {
                                        assert(r0[k] == x);
                                        assert(r0.contains(x));
                                        let j = choose|j: int| 0 <= j < i && j < candidates && #[trigger] peer_rank(peers@[j].node_id) == x
                                            && peers@[j].node_id != me;
                                        assert(0 <= j < i + 1 && j < candidates && peer_rank(peers@[j].node_id) == x && peers@[j].node_id != me);
                                    } else {
                                        assert(peer_rank(peers@[i as int].node_id) == x);
                                    }
                                }
                                if exists|j: int| 0 <= j < i + 1 && j < candidates && #[trigger] peer_rank(peers@[j].node_id) == x
                                    && peers@[j].node_id != me {
                                    let j = choose|j: int| 0 <= j < i + 1 && j < candidates && #[trigger] peer_rank(peers@[j].node_id) == x
                                        && peers@[j].node_id != me;
                                    if j < i {
                                        assert(r0.contains(x));
                                        let k = choose|k: int| 0 <= k < r0.len() && r0[k] == x;
                                        assert(r1[k] == x);
                                    } else {
                                        assert(r1[r0.len() as int] == x);
                                    }
                                }
                            }
                        }
                    } else {
                        proof { // [fix, KAD-16] past the candidates: the address only
                            assert forall|x: spec::PeerId| #[trigger] ranks(others@).contains(x)
                                <==> exists|j: int| 0 <= j < i + 1 && j < candidates && #[trigger] peer_rank(peers@[j].node_id) == x
                                    && peers@[j].node_id != me by {
                                if exists|j: int| 0 <= j < i + 1 && j < candidates && #[trigger] peer_rank(peers@[j].node_id) == x
                                    && peers@[j].node_id != me {
                                    let j = choose|j: int| 0 <= j < i + 1 && j < candidates && #[trigger] peer_rank(peers@[j].node_id) == x
                                        && peers@[j].node_id != me;
                                    assert(j < i);
                                }
                            }
                        }
                    }
                } else {
                    proof {
                        broadcast use crate::ports::kad::shims::libp2p_identity::axiom_peer_bytes_injective;
                        assert(peers@[i as int].node_id == me);
                        assert forall|x: spec::PeerId| #[trigger] ranks(others@).contains(x)
                            <==> exists|j: int| 0 <= j < i + 1 && j < candidates && #[trigger] peer_rank(peers@[j].node_id) == x
                                && peers@[j].node_id != me by {
                            if exists|j: int| 0 <= j < i + 1 && j < candidates && #[trigger] peer_rank(peers@[j].node_id) == x
                                && peers@[j].node_id != me {
                                let j = choose|j: int| 0 <= j < i + 1 && j < candidates && #[trigger] peer_rank(peers@[j].node_id) == x
                                    && peers@[j].node_id != me;
                                assert(j < i);
                            }
                        }
                    }
                }
                i += 1;
            }
            let ghost cl = ranks(others@);
            proof {
                query.lemma_iter_frame(&q0);
                assert forall|x: spec::PeerId| #[trigger] cl.contains(x)
                    <==> exists|j: int| 0 <= j < pc.len() && #[trigger] peer_rank(pc[j].node_id) == x && pc[j].node_id != me by {
                    if cl.contains(x) {
                        let j = choose|j: int| 0 <= j < i && j < candidates && #[trigger] peer_rank(peers@[j].node_id) == x
                            && peers@[j].node_id != me;
                        assert(pc[j] == peers@[j]);
                    }
                    if exists|j: int| 0 <= j < pc.len() && #[trigger] peer_rank(pc[j].node_id) == x && pc[j].node_id != me {
                        let j = choose|j: int| 0 <= j < pc.len() && #[trigger] peer_rank(pc[j].node_id) == x && pc[j].node_id != me;
                        assert(pc[j] == peers@[j]);
                        assert(0 <= j < i && j < candidates && peer_rank(peers@[j].node_id) == x && peers@[j].node_id != me);
                    }
                }
                lemma_reported(pc, me, cl);
            }
            // [port, K3-5, T13-shell] `query.on_success(source, others_iter.map(|kp| kp.node_id))` -> over the collected peers
            let ghost cl2 = others@.map_values(|p: PeerId| peer_rank(p)); // [port, K7-2, I]
            let ghost qp = *query;
            let taken = query.on_success_collected(source, others); // [fix, KAD-18]
            proof { // [port, K7-2] the paths: the spec's `learn_paths`
                assert(cl2 == cl);
                let rk = peer_rank(*source);
                lemma_success_paths(qp, *query, rk, cl, reported(pc, me));
                let aw = crate::ports::kad::query::takes(qp, rk);
                lemma_learnt_transfer(qp, q0, *query, *query, rk, reported(pc, me), aw);
            }
            taken
        } else {
            false
        }
    }

    /// Collects all peers who are known to be providers of the value for a given `Multihash`.
    // [port, K3-5, T3] `self.store.providers(key).into_iter().filter_map(|p| {..}).take(k).collect()` -> a loop over the
    // copies, in order, that stops once `k` peers are collected (`take` asks the filter for no more); the closure's
    // body inlined (its `return None` skips the copy), the copy borrowed and its moved `addresses` cloned
    #[verifier::spinoff_prover] // [port, K3-5] a separate solver
    fn provider_peers(&mut self, key: &record::Key, source: &PeerId) -> (r: Vec<KadPeer>)
        requires old(self).inv(), // [port, K3-5] contract
        ensures
            self.gsent == old(self).gsent, self.grecvd == old(self).grecvd, // [A24, KIO] no I/O: both records as they were
            self.inv(), self.gtab@ == self.kbuckets, gl::log_grows(old(self).log_of(), self.log_of()),
            crate::ports::kad::surface::inputs::quiet(old(self).log_of(), self.log_of()), // [8.6] no packet consumed
            self.local_peer_id == old(self).local_peer_id, self.gcfg == old(self).gcfg,
            self.queued_events == old(self).queued_events, // [outputs] the queue is kept
            // each provider returned is one of the node's for the key, live at one reading (the earliest of the readings
            // its entries were checked at)
            exists|t: nat| #[trigger] providers_live(self.node_view(), crate::ports::kad::surface::views::key_view(*key), r@, t),
    {
        broadcast use crate::ports::kad::surface::inputs::group_quiet; // [8.6] quiet growth chains
        self.catch_up(); // [port, K3-5, I]
        let ghost kv = crate::ports::kad::surface::views::key_view(*key);
        let ps = self.store.providers(key);
        let n = self.queries.config().replication_factor.get();
        let mut out: Vec<KadPeer> = Vec::new();
        let ghost mut tmin: nat = 0; // [port, K3-5, I] the earliest reading of a provider collected
        let mut i: usize = 0;
        while out.len() < n && i < ps.len()
            invariant
                self.gsent == old(self).gsent, self.grecvd == old(self).grecvd, // [A24, KIO] no I/O in the loop
                self.inv(), self.gtab@ == self.kbuckets, gl::log_grows(old(self).log_of(), self.log_of()), 0 <= i <= ps.len(), kv == crate::ports::kad::surface::views::key_view(*key),
                crate::ports::kad::surface::inputs::quiet(old(self).log_of(), self.log_of()), // [8.6]
                self.local_peer_id == old(self).local_peer_id, self.gcfg == old(self).gcfg,
                self.queued_events == old(self).queued_events, // [outputs]
                ps@.map_values(|p: ProviderRecord| peer_rank(p.provider)).no_duplicates(),
                forall|j: int| i <= j < ps@.len() ==> self.store.providers_view().contains_key((kv, peer_rank((#[trigger] ps@[j]).provider)))
                    && self.store.providers_view()[(kv, peer_rank(ps@[j].provider))] == ps@[j],
                forall|j: int| 0 <= j < out@.len() ==> exists|k: int| 0 <= k < i && (#[trigger] ps@[k]).provider == (#[trigger] out@[j]).node_id,
                forall|j: int| 0 <= j < out@.len() ==> {
                    let kp = (kv, peer_rank((#[trigger] out@[j]).node_id));
                    self.node_view().providers.contains_key(kp) && spec::live(self.node_view().providers[kp].expires, tmin)
                },
            decreases ps.len() - i,
        {
            broadcast use crate::ports::kad::surface::inputs::group_quiet; // [8.6] quiet growth chains (a loop body is its own query)
            let p = &ps[i];
            // [port, K3-5, I] the reading is bound so that ghost code can name it (same evaluation order)
            let now = Instant::now();
            if p.is_expired(now) {
                let ghost b0 = *self;
                self.store.remove_provider(key, &p.provider);
                proof {
                    assert forall|j: int| i < j < ps@.len() implies peer_rank((#[trigger] ps@[j]).provider) != peer_rank(ps@[i as int].provider) by {
                        assert(ps@.map_values(|p: ProviderRecord| peer_rank(p.provider))[j] == peer_rank(ps@[j].provider));
                        assert(ps@.map_values(|p: ProviderRecord| peer_rank(p.provider))[i as int] == peer_rank(ps@[i as int].provider));
                    }
                }
                self.log_expire_provider(Ghost(b0), Ghost(kv), Ghost(peer_rank(p.provider)), Ghost(now));
                proof {
                    assert forall|j: int| 0 <= j < out@.len() implies {
                        let kp = (kv, peer_rank((#[trigger] out@[j]).node_id));
                        self.node_view().providers.contains_key(kp) && spec::live(self.node_view().providers[kp].expires, tmin)
                    } by {
                        // a provider collected earlier is not this one: each provider is listed once
                        let k = choose|k: int| 0 <= k < i && (#[trigger] ps@[k]).provider == out@[j].node_id;
                        assert(ps@.map_values(|p: ProviderRecord| peer_rank(p.provider))[k] == peer_rank(ps@[k].provider));
                        assert(ps@.map_values(|p: ProviderRecord| peer_rank(p.provider))[i as int] == peer_rank(ps@[i as int].provider));
                        assert(b0.node_view().providers.contains_key((kv, peer_rank(out@[j].node_id))));
                    }
                }
            } else if &p.provider != source {
                let node_id = p.provider;
                let multiaddrs = p.addresses.clone(); // [port, K3-5, T3] moved from the owned copy in the original
                let connection_ty = if self.connected_peers.contains(&node_id) {
                    ConnectionType::Connected
                } else {
                    ConnectionType::NotConnected
                };
                // [port, K3-5, T3] the `if .. { .. } else { .. }.map(|multiaddrs| KadPeer { .. })` -> the addresses first,
                // then the peer pushed when there are some (the `filter_map`'s `Some`)
                let addrs = if multiaddrs.is_empty() {
                    // The provider is either the local node and we fill in
                    // the local addresses on demand, or it is a legacy
                    // provider record without addresses, in which case we
                    // try to find addresses in the routing table, as was
                    // done before provider records were stored along with
                    // their addresses.
                    if &node_id == self.kbuckets.local_key().preimage() {
                        // [port, K3-5, T9-call] `.iter().chain(..iter()).cloned().collect::<Vec<_>>()` -> a forward
                        Some(crate::ports::kad::shims::libp2p_swarm::listen_external_addrs_k3(&self.listen_addresses, &self.external_addresses))
                    } else {
                        let key = kbucket::Key::from(node_id);
                        self.table_addrs_k3(&key) // [port, K3-5, T13-shell] the entry lookup and its logging
                    }
                } else {
                    Some(multiaddrs)
                };
                if let Some(multiaddrs) = addrs {
                    let ghost o0 = out@;
                    out.push(KadPeer {
                        node_id,
                        multiaddrs,
                        connection_ty,
                    });
                    proof {
                        let t = crate::ports::kad::surface::views::time_of(now);
                        let t2 = if o0.len() == 0 || t < tmin { t } else { tmin };
                        assert(self.store.providers_view().contains_key((kv, peer_rank(ps@[i as int].provider))));
                        assert forall|j: int| 0 <= j < out@.len() implies {
                            let kp = (kv, peer_rank((#[trigger] out@[j]).node_id));
                            self.node_view().providers.contains_key(kp) && spec::live(self.node_view().providers[kp].expires, t2)
                        } by {
                            if j < o0.len() { assert(out@[j] == o0[j]); }
                        }
                        assert forall|j: int| 0 <= j < out@.len() implies exists|k: int| 0 <= k < i + 1
                            && (#[trigger] ps@[k]).provider == (#[trigger] out@[j]).node_id by {
                            if j < o0.len() { assert(out@[j] == o0[j]); } else { assert(ps@[i as int].provider == out@[j].node_id); }
                        }
                        tmin = t2;
                    }
                }
            }
            i += 1;
        }
        proof { assert(providers_live(self.node_view(), kv, out@, tmin)); } // [port, K3-5, I]
        out
    }

    /// [port, K3-5, T13-shell] `self.kbuckets.entry(&key).as_mut().and_then(|e| e.view()).map(|e| e.node.value.clone()
    /// .into_vec())` (in `provider_peers`): the entry lookup applies its bucket's pending candidate, which is logged
    /// (`log_lookup`, no change to the entry); the addresses of a present or pending entry.
    fn table_addrs_k3(&mut self, key: &kbucket::Key<PeerId>) -> (r: Option<Vec<Multiaddr>>)
        requires old(self).inv(), old(self).gtab@ == old(self).kbuckets,
        ensures self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), self.gtab@ == self.kbuckets, self.store == old(self).store, // [H] the log only grows
            crate::ports::kad::surface::inputs::quiet(old(self).log_of(), self.log_of()), // [8.6] no packet consumed
            self.gsent == old(self).gsent, self.grecvd == old(self).grecvd, // [A24, KIO] no I/O: both records as they were
            self.node_view().providers == old(self).node_view().providers,
            self.queued_events == old(self).queued_events, // [outputs] the queue is kept
            self.local_peer_id == old(self).local_peer_id, self.gcfg == old(self).gcfg,
    {
        broadcast use crate::ports::kad::surface::inputs::group_quiet; // [8.6] quiet growth chains
        let ghost log0 = self.glog@@;
        let ghost t0 = self.kbuckets;
        let ghost v0 = self.node_view();
        let ghost man0 = self.gmanual();
        proof { reveal(table_inv); }
        let r = match self.kbuckets.entry(key) {
            Some(mut e) => {
                let ghost i = crate::protocol::Kademlia::types::bucket_of(t0.local_rank(), kbucket::key_rank(*key));
                let ghost mid = e.lent();
                let a = entry_addrs_k3(&mut e);
                let ghost fin = self.kbuckets.bucket_view(i as int);
                proof {
                    reveal(table_inv);
                    crate::ports::kad::table_log::lemma_with_bucket(gl::replay(self.gid(), log0), i, mid.view_b());
                    assert(kbucket::placed(fin, self.gid(), i));
                }
                self.log_lookup(Ghost(log0), Ghost(t0), Ghost(v0), Ghost(i), Ghost(mid.view_b()), Ghost(mid.spec_gnow()),
                    Ghost(fin), Ghost(man0), Ghost(snode::Step::RemoveEntry { peer: kbucket::key_rank(*key) }));
                a
            }
            None => None,
        };
        r
    }

    /// Updates the routing table with a new connection status and address of a peer.
    fn connection_updated(
        &mut self,
        peer: PeerId,
        address: Option<Multiaddr>,
        new_status: NodeStatus,
    )
        requires
            old(self).inv(), // [port, K3] contract
            // [port, K3] the handler boundary, discharged at the call sites (KG2): a peer reported connected has confirmed
            // the protocol, which a server-mode peer does
            // [K3-5] the peer's address is known only on a connection the node dialed (`ProtocolConfirmed`)
            new_status == NodeStatus::Connected && address is Some ==> old(self).gcfg@.servers.contains(peer_rank(peer)),
        ensures self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            crate::ports::kad::surface::inputs::quiet(old(self).log_of(), self.log_of()), // [8.6] no packet consumed
            self.gsent == old(self).gsent, self.grecvd == old(self).grecvd, // [A24, KIO] no I/O: both records as they were
    {
        broadcast use crate::ports::kad::surface::inputs::group_quiet; // [8.6] quiet growth chains
        let key = kbucket::Key::from(peer);
        self.catch_up(); // [port, K3, I]
        let ghost log0 = self.glog@@;
        let ghost t0 = self.kbuckets;
        let ghost v0 = self.node_view();
        let ghost man0 = self.gmanual();
        let ghost rk = kbucket::key_rank(key);
        let ghost i = spec::bucket_of(self.gid(), rk);
        let ghost conn = new_status == NodeStatus::Connected;
        proof {
            reveal(table_inv);
            kbucket::lemma_key_clone_keeps_rank::<PeerId>();
            crate::ports::kad::kbucket::axiom_asref_key(&key);
            crate::ports::kad::surface::views::axiom_rank_of_peer_kb(peer);
        }
        match self.kbuckets.entry(&key) {
            Some(kbucket::Entry::Present(mut entry, old_status)) => {
                let ghost mid = *entry.0.bucket; // [port, K3, I]
                // [port, K3, I] the entry's new status: one segment, `UpdateStatus` (and `DropPending` when the
                // least-recently connected entry reconnects)
                let ghost op = if old_status != new_status {
                    spec::Bucket { entries: mid.view_b().entries.insert(rk, conn), ..mid.view_b() }
                } else { mid.view_b() };
                let ghost step = snode::Step::UpdateStatus { peer: rk, connected: conn };
                if old_status != new_status {
                    entry.update(new_status)
                }
                let ghost b1 = *entry.0.bucket; // [port, K3, I]
                // [port, T3-edition] let chain (edition 2024) -> nested `if`, same evaluation order
                if let Some(address) = address {
                    if entry.value().insert(address) {
                    let ghost b2 = *entry.0.bucket; // [port, K3, I]
                    proof { b2.lemma_keeps_keys(&b1); }
                    // [port, K3, I] the event's fields are bound in order, so that the table's segments can be logged
                    // between the two lookups
                    let addresses = entry.value().clone();
                    proof { entry.0.bucket.lemma_keeps_keys(&b2); }
                    self.log_lookup(Ghost(log0), Ghost(t0), Ghost(v0), Ghost(i), Ghost(mid.view_b()), Ghost(mid.spec_gnow()),
                        Ghost(op), Ghost(man0), Ghost(step));
                    let ghost log1 = self.glog@@;
                    let ghost t1 = self.kbuckets;
                    let ghost v1 = self.node_view();
                    proof { reveal(table_inv); }
                    let bucket_range = self
                        .kbuckets
                        .bucket(&key)
                        .map(|b| b.range())
                        .expect("Not kbucket::Entry::SelfEntry.");
                    self.log_maint(Ghost(log1), Ghost(t1), Ghost(v1));
                    self.queued_events
                        .push_back(ToSwarm::GenerateEvent(Event::RoutingUpdated {
                            peer,
                            is_new_peer: false,
                            addresses,
                            old_peer: None,
                            bucket_range,
                        }))
                    } else {
                        proof { entry.0.bucket.lemma_keeps_keys(&b1); }
                        self.log_lookup(Ghost(log0), Ghost(t0), Ghost(v0), Ghost(i), Ghost(mid.view_b()), Ghost(mid.spec_gnow()),
                            Ghost(op), Ghost(man0), Ghost(step));
                    }
                } else {
                    self.log_lookup(Ghost(log0), Ghost(t0), Ghost(v0), Ghost(i), Ghost(mid.view_b()), Ghost(mid.spec_gnow()),
                        Ghost(op), Ghost(man0), Ghost(step));
                }
            }

            Some(kbucket::Entry::Pending(mut entry, old_status)) => {
                let ghost mid = *entry.0.bucket; // [port, K3, I]
                if let Some(address) = address {
                    entry.value().insert(address);
                    proof { entry.0.bucket.lemma_keeps_keys(&mid); } // [port, K3, I]
                }
                if old_status != new_status {
                    entry.update(new_status);
                }
                // [port, K3, I] the candidate's new status: one segment, `UpdatePendingStatus`
                self.log_lookup(Ghost(log0), Ghost(t0), Ghost(v0), Ghost(i), Ghost(mid.view_b()), Ghost(mid.spec_gnow()),
                    Ghost(self.kbuckets.bucket_view(i as int)), Ghost(man0),
                    Ghost(snode::Step::UpdatePendingStatus { bucket: i, connected: conn }));
            }

            Some(kbucket::Entry::Absent(entry)) => {
                let ghost mid = *entry.0.bucket; // [port, K3, I]
                let ghost nostep = snode::Step::DropPending { bucket: i };
                // Only connected nodes with a known address are newly inserted.
                if new_status != NodeStatus::Connected {
                    self.log_lookup(Ghost(log0), Ghost(t0), Ghost(v0), Ghost(i), Ghost(mid.view_b()), Ghost(mid.spec_gnow()),
                        Ghost(mid.view_b()), Ghost(man0), Ghost(nostep)); // [port, K3, I]
                    return;
                }
                match (address, self.kbucket_inserts) {
                    (None, _) => {
                        self.log_lookup(Ghost(log0), Ghost(t0), Ghost(v0), Ghost(i), Ghost(mid.view_b()), Ghost(mid.spec_gnow()),
                            Ghost(mid.view_b()), Ghost(man0), Ghost(nostep)); // [port, K3, I]
                        self.queued_events
                            .push_back(ToSwarm::GenerateEvent(Event::UnroutablePeer { peer }));
                    }
                    (Some(a), BucketInserts::Manual) => {
                        self.log_lookup(Ghost(log0), Ghost(t0), Ghost(v0), Ghost(i), Ghost(mid.view_b()), Ghost(mid.spec_gnow()),
                            Ghost(mid.view_b()), Ghost(man0), Ghost(nostep)); // [port, K3, I]
                        self.queued_events
                            .push_back(ToSwarm::GenerateEvent(Event::RoutablePeer {
                                peer,
                                address: a,
                            }));
                    }
                    (Some(a), BucketInserts::OnConnected) => {
                        let addresses = Addresses::new(a);
                        match entry.insert(addresses.clone(), new_status) {
                            kbucket::InsertResult::Inserted => {
                                // [port, K3, I] one segment: a server-mode peer joins
                                proof { mid.lemma_view_len(); }
                                self.log_lookup(Ghost(log0), Ghost(t0), Ghost(v0), Ghost(i), Ghost(mid.view_b()),
                                    Ghost(mid.spec_gnow()), Ghost(self.kbuckets.bucket_view(i as int)), Ghost(man0),
                                    Ghost(snode::Step::Insert { peer: rk, connected: conn }));
                                let ghost log1 = self.glog@@;
                                let ghost t1 = self.kbuckets;
                                let ghost v1 = self.node_view();
                                proof { reveal(table_inv); }
                                let ghost st0 = self.bootstrap_status; // [port, K7-1]
                                self.bootstrap_on_low_peers();
                                proof { lemma_boot_ok(self.queries, st0, self.queries, self.bootstrap_status); } // [port, K7-1]
                                self.log_maint(Ghost(log1), Ghost(t1), Ghost(v1));
                                let ghost log2 = self.glog@@;
                                let ghost t2 = self.kbuckets;
                                let ghost v2 = self.node_view();
                                proof { reveal(table_inv); }
                                // [port, K3, I] the event's last field is bound first, so that its lookup can be logged
                                let bucket_range = self
                                    .kbuckets
                                    .bucket(&key)
                                    .map(|b| b.range())
                                    .expect("Not kbucket::Entry::SelfEntry.");
                                self.log_maint(Ghost(log2), Ghost(t2), Ghost(v2));

                                let event = Event::RoutingUpdated {
                                    peer,
                                    is_new_peer: true,
                                    addresses,
                                    old_peer: None,
                                    bucket_range,
                                };
                                self.queued_events.push_back(ToSwarm::GenerateEvent(event));
                            }
                            kbucket::InsertResult::Full => {
                                self.log_lookup(Ghost(log0), Ghost(t0), Ghost(v0), Ghost(i), Ghost(mid.view_b()),
                                    Ghost(mid.spec_gnow()), Ghost(mid.view_b()), Ghost(man0), Ghost(nostep)); // [port, K3, I]
                                crate::ports::kad::shims::tracing::debug!(
                                    %peer,
                                    "Bucket full. Peer not added to routing table"
                                );
                                let address = addresses.first().clone();
                                self.queued_events.push_back(ToSwarm::GenerateEvent(
                                    Event::RoutablePeer { peer, address },
                                ));
                            }
                            kbucket::InsertResult::Pending { disconnected } => {
                                // [port, K3, I] one segment at the insertion's clock reading: the peer becomes the candidate
                                let ghost cand = self.kbuckets.bucket_view(i as int).pending.unwrap();
                                self.gnow = Ghost(self.kbuckets.bucket_at(i as int).spec_gnow());
                                proof { mid.lemma_view_len(); }
                                self.log_lookup(Ghost(log0), Ghost(t0), Ghost(v0), Ghost(i), Ghost(mid.view_b()),
                                    Ghost(mid.spec_gnow()), Ghost(self.kbuckets.bucket_view(i as int)), Ghost(man0),
                                    Ghost(snode::Step::SetPending { peer: rk, connected: cand.connected, deadline: cand.deadline,
                                        manual: false }));
                                let address = addresses.first().clone();
                                self.queued_events.push_back(ToSwarm::GenerateEvent(
                                    Event::PendingRoutablePeer { peer, address },
                                ));

                                // `disconnected` might already be in the process of re-connecting.
                                // In other words `disconnected` might have already re-connected but
                                // is not yet confirmed to support the Kademlia protocol via
                                // [`HandlerEvent::ProtocolConfirmed`].
                                //
                                // Only try dialing peer if not currently connected.
                                if !self.connected_peers.contains(disconnected.preimage()) {
                                    self.queued_events.push_back(ToSwarm::Dial {
                                        opts: DialOpts::peer_id(disconnected.into_preimage())
                                            .build(),
                                    })
                                }
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }

    /// A new peer has been inserted in the routing table but we check if the routing
    /// table is currently small (less that `K_VALUE` peers are present) and only
    /// trigger a bootstrap in that case
    #[verifier::external_body] // [port, K3] sums the bucket sizes through iterator adapters; trusted for what it states
    fn bootstrap_on_low_peers(&mut self)
        ensures // [port, K3] the walk over the buckets applies their pending candidates; only the bootstrap status changes besides
            *self == (Behaviour { kbuckets: self.kbuckets, bootstrap_status: self.bootstrap_status, ..*old(self) }),
            // `trigger` sets a throttle timer only when a throttle is configured
            old(self).bootstrap_status.disabled() ==> self.bootstrap_status.disabled(),
            self.bootstrap_status.requests() == old(self).bootstrap_status.requests(), // [port, K7-1]
            self.kbuckets.spec_local_key() == old(self).kbuckets.spec_local_key(),
            self.kbuckets.spec_bucket_size() == old(self).kbuckets.spec_bucket_size(),
            self.kbuckets.num_buckets() == old(self).kbuckets.num_buckets(),
            forall|j: int| 0 <= j < 256 ==> #[trigger] kbucket::bucket_maint(old(self).kbuckets.bucket_at(j), self.kbuckets.bucket_at(j)),
    {
        if self
            .kbuckets()
            .map(|kbucket| kbucket.num_entries())
            .sum::<usize>()
            < K_VALUE.get()
        {
            self.bootstrap_status.trigger();
        }
    }

    /// [port, K7-1] The bootstrap arm of `query_finished` (coupling.md §15 B2): the phase ends (`EndStep`); with a target
    /// left the query continues for it under its identifier (`Continue` and the new iterator's seeds), otherwise the
    /// bootstrap ends (`on_finish`).
    #[verifier::spinoff_prover] // [port, K7-1] a separate solver
    fn bootstrap_finished_k3(&mut self, query_id: QueryId, stats: QueryStats, peer: PeerId,
        remaining: Option<vec::IntoIter<kbucket::Key<PeerId>>>, step: ProgressStep, next_phase: usize, Ghost(qv): Ghost<Query>)
        -> (r: Option<Event>)
        requires
            next_phase == qv.spec_phase() + 1, // [fix, KAD-02]
            old(self).inv(), qv.spec_id() == query_id,
            qv.spec_info() == (QueryInfo::Bootstrap { peer, remaining, step }),
            old(self).gqueries_of().contains_key(query_id.idx()), old(self).queries.at(query_id.idx()) is None,
            pq_ok(qv, old(self).gqueries_of()[query_id.idx()]), qv.spec_num_results() == old(self).gcfg@.replication,
            boot_room(old(self).queries, old(self).bootstrap_status),
            announced(qv.spec_info(), old(self).local_peer_id),
        ensures self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            self.gsent == old(self).gsent, self.grecvd == old(self).grecvd, // [A24, KIO] no I/O: both records as they were
            r matches Some(e) ==> crate::ports::kad::surface::outputs::event_ok(e, self.log_of()), // [outputs, K3-10] (a bootstrap's: nothing to bind)
    {
        let mut step = step;
        let ghost m = query_id.idx(); // [port, K7-1, I]
        let ghost outs0 = self.goutputs();
        proof { self.lemma_phase_unreported(m, qv); lemma_reported_outputs(self.node_view(), outs0, m); }
        self.log_end_step(Ghost(m), Ghost(true)); // [port, K7-1, I] the phase ends (`EndStep { finish: true }`)
        proof {
            lemma_reported_outputs(self.node_view(), outs0, m);
            self.lemma_refile_pre(m, query_id);
            lemma_boot_room_pos(self.queries, self.bootstrap_status);
        }
                let local_key = *self.kbuckets.local_key();
                // [port, K7-1, T3] `remaining.unwrap_or_else(|| { debug_assert_eq!(..); <walk> })` -> a `match`: the
                // `debug_assert_eq!` an abort (K2's rule), the closure's body the walk `bootstrap_targets_k3` (T13-shell)
                let mut remaining = match remaining {
                    Some(r) => r,
                    None => {
                        if !(peer == *local_key.preimage()) {
                            crate::ports::kad::shims::std_specs::abort("assertion failed: peer == local_key.preimage()");
                        }
                        let ghost b1 = *self;
                        let r = self.bootstrap_targets_k3();
                        proof { b1.lemma_walked_inv(self); }
                        r
                    }
                };

                // [port, K7-1, T9-call] `remaining.len()` -> the forward `into_iter_len_k3`
                let num_remaining = crate::ports::kad::shims::std_specs::into_iter_len_k3(&remaining) as u32;

                // [port, K7-1, T9-call] `remaining.next()` -> the forward `next_target_k3` (KG36)
                if let Some(target) = crate::ports::kad::shims::std_specs::next_target_k3(&mut remaining) {
                    let info = QueryInfo::Bootstrap {
                        peer: *target.preimage(),
                        remaining: Some(remaining),
                        step: step.next(),
                    };
                    self.continue_phase_k3(query_id, target, info, next_phase, Ghost(qv));
                } else {
                    step.last = true;
                    let ghost st0 = self.bootstrap_status; // [port, K7-1, I]
                    self.bootstrap_status.on_finish();
                    proof { lemma_boot_back(self.queries, st0, self.queries, self.bootstrap_status, query_id); }
                };

                Some(Event::OutboundQueryProgressed {
                    id: query_id,
                    stats,
                    result: QueryResult::Bootstrap(Ok(BootstrapOk {
                        peer,
                        num_remaining,
                    })),
                    step,
                })
    }

    /// [port, K7-1, I] The phase of bootstrap query `qv` that has just ended reported no result: the spec query is active
    /// until the phase ends, and a reported lookup has ended (`closest_ok`).
    proof fn lemma_phase_unreported(&self, m: spec::QueryId, qv: Query)
        requires
            self.inv(), qv.spec_id().idx() == m, qv.spec_info() is Bootstrap,
            self.gqueries_of().contains_key(m), self.queries.at(m) is None, pq_ok(qv, self.gqueries_of()[m]),
        ensures
            !snode::reported(self.node_view(), m), self.gqueries_of()[m].active, self.gqueries_of()[m].kind is FindNode,
    {
        let v = self.node_view();
        crate::protocol::Kademlia::node_inv::lemma_log_node_ok(self.gcfg@, self.gid(), self.glog@@);
        assert(v.queries[m] == self.gqueries_of()[m]);
        if snode::reported(v, m) {
            let j = choose|j: int| 0 <= j < v.outputs.len() && snode::closest_of(#[trigger] v.outputs[j], m);
            assert(crate::protocol::Kademlia::lookup::closest_ok(self.gcfg@, v, v.outputs[j]));
        }
    }

    /// [port, K7-1, I] The common tail of the bootstrap arms: the next phase's iterator under the query's identifier
    /// (`self.queries.continue_iter_closest(query_id, target, self.kbuckets.closest_keys(&target), info)`, the code's
    /// two statements) and its log (`Continue` and the seeds).
    #[verifier::spinoff_prover] // [port, K7-1] a separate solver
    fn continue_phase_k3(&mut self, query_id: QueryId, target: kbucket::Key<PeerId>, info: QueryInfo, phase: usize,
        Ghost(qv): Ghost<Query>)
        requires
            phase == old(self).gqueries_of()[query_id.idx()].step + 1, // [fix, KAD-02] the next phase is the next step
            old(self).inv(), qv.spec_id() == query_id, qv.spec_info() is Bootstrap,
            old(self).gqueries_of().contains_key(query_id.idx()), old(self).queries.at(query_id.idx()) is None,
            !old(self).gqueries_of()[query_id.idx()].active, old(self).gqueries_of()[query_id.idx()].kind is FindNode,
            crate::protocol::Kademlia::lookup_defs::find_count(old(self).gqueries_of()[query_id.idx()]) == old(self).gcfg@.replication,
            !snode::reported(old(self).node_view(), query_id.idx()),
            boot_room(old(self).queries, old(self).bootstrap_status),
            kbucket::honest_key(target),
            info matches QueryInfo::Bootstrap { peer, remaining: Some(_), step } && peer == target.spec_preimage() && !step.last,
        ensures self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            self.gsent == old(self).gsent, self.grecvd == old(self).grecvd, // [A24, KIO] no I/O: both records as they were
    {
        let ghost m = query_id.idx();
        let ghost outs0 = self.goutputs();
        proof { lemma_reported_outputs(self.node_view(), outs0, m); }
        self.catch_up();
        let ghost log1 = self.glog@@;
        let ghost t0 = self.kbuckets;
        let ghost v1 = self.node_view();
        proof { lemma_reported_outputs(v1, outs0, m); }
        let ghost p0 = self.queries;
        let ghost st = self.bootstrap_status;
        proof { self.lemma_refile_pre(m, query_id); }
        let peers = self.kbuckets.closest_keys(&target);
        let ghost rem = peers.remaining();
        proof {
            lemma_query_cfg(self.queries, gl::replay(peer_rank(self.local_peer_id), self.glog@@).queries /* [ghost-mirrors] gqueries_of(), field-wise: `peers` borrows the table */, self.gcfg@);
            assert(crate::ports::kad::shims::std_specs::into_iter_remaining::<kbucket::Key<PeerId>, _>(peers) == rem);
        }
        self.queries.continue_iter_closest(query_id, target, peers, info, phase); // [fix, KAD-02] the next phase
        // [port, K7-2] the new paths are fresh. [StateMatch, coupling.md §20.5] Right after the call that ensures it:
        // further down, once `inv_body` is regrouped, Z3 gives up on the instantiation (incomplete quantifiers)
        proof { lemma_fresh_paths(self.queries.pool()[query_id]); }
        let ghost cs = self.queries.pool()[query_id].cands();
        let ghost kv = crate::ports::kad::surface::views::key_of_kb(kbucket::into_kb(target));
        proof {
            lemma_seeds_of(rem, self.kbuckets);
            assert(seeds_ok(seeds_of(rem), cs, self.kbuckets));
            kbucket::axiom_into_kb_key(target);
            kbucket::axiom_honest_key(target);
            lemma_boot_back(p0, st, self.queries, self.bootstrap_status, query_id);
            reveal(table_inv); // KG16: the replication parameter is `K_VALUE`
        }
        let ghost seeds = choose|sq: Seq<spec::PeerId>| seeds_ok(sq, cs, self.kbuckets);
        self.log_continue(Ghost(log1), Ghost(t0), Ghost(v1), Ghost(p0), Ghost(query_id), Ghost(kv), Ghost(seeds));
    }

    /// [port, K7-1, T13-shell] The body of the closure `query_finished`'s bootstrap arm passes to `unwrap_or_else`: a
    /// random key in each bucket farther than the first non-empty one, verbatim. Trusted for what it states: the walk over
    /// the buckets applies their pending candidates, nothing else changes (KG36: the keys are peers' keys).
    #[verifier::external_body]
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    fn bootstrap_targets_k3(&mut self) -> (r: vec::IntoIter<kbucket::Key<PeerId>>)
        ensures old(self).walked(&*final(self)),
    {
        let local_key = *self.kbuckets.local_key();
                    self.kbuckets
                        .iter()
                        .skip_while(|b| b.is_empty())
                        .skip(1) // Skip the bucket with the closest neighbour.
                        .map(|b| {
                            // Try to find a key that falls into the bucket. While such keys can
                            // be generated fully deterministically, the current libp2p kademlia
                            // wire protocol requires transmission of the preimages of the actual
                            // keys in the DHT keyspace, hence for now this is just a "best effort"
                            // to find a key that hashes into a specific bucket. The probabilities
                            // of finding a key in the bucket `b` with as most 16 trials are as
                            // follows:
                            //
                            // Pr(bucket-255) = 1 - (1/2)^16   ~= 1
                            // Pr(bucket-254) = 1 - (3/4)^16   ~= 1
                            // Pr(bucket-253) = 1 - (7/8)^16   ~= 0.88
                            // Pr(bucket-252) = 1 - (15/16)^16 ~= 0.64
                            // ...
                            let mut target = kbucket::Key::from(PeerId::random());
                            for _ in 0..16 {
                                let d = local_key.distance(&target);
                                if b.contains(&d) {
                                    break;
                                }
                                target = kbucket::Key::from(PeerId::random());
                            }
                            target
                        })
                        .collect::<Vec<_>>()
                        .into_iter()
    }

    /// Handles a finished (i.e. successful) query.
    #[verifier::spinoff_prover] // [port, K3] a separate solver: the proof is near the limit in the module's shared one
    fn query_finished(&mut self, q: Query) -> (r: Option<Event>)
        requires // [port, K3] contract: the pool has just removed `q`, its view frozen in its ghost record (§10)
            old(self).inv(), q.wf(),
            old(self).gqueries_of().contains_key(q.spec_id().idx()), old(self).queries.at(q.spec_id().idx()) is None,
            pq_ok(q, old(self).gqueries_of()[q.spec_id().idx()]),
            query_view(q, old(self).gqueries_of()[q.spec_id().idx()]) == old(self).gqueries_of()[q.spec_id().idx()],
            q.spec_info() is GetClosestPeers && !q.is_disjoint() ==> crate::protocol::Kademlia::lookup_defs::ready(q.cands(),
                q.spec_num_results(), crate::ports::kad::surface::views::key_of_kb(q.spec_target())),
            q.spec_finished(), // [port, K7-2] with disjoint paths, every path finished (and ready: `pq_ok`)
            q.looks_up() && !(q.spec_info() is GetClosestPeers) ==> q.spec_num_results() == old(self).gcfg@.replication,
            q.spec_info() is Bootstrap ==> boot_room(old(self).queries, old(self).bootstrap_status), // [port, K7-1]
            announced(q.spec_info(), old(self).local_peer_id),
        ensures self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            self.gsent == old(self).gsent, self.grecvd == old(self).grecvd, // [A24, KIO] no I/O: both records as they were
            r matches Some(e) ==> crate::ports::kad::surface::outputs::event_ok(e, self.log_of()), // [outputs, K3-10]
    {
        let query_id = q.id();
        let ghost m = query_id.idx(); // [port, K3, I]
        let ghost qv = q;
        let ghost mq = self.gqueries_of()[m];
        crate::ports::kad::shims::tracing::trace!(query=?query_id, "Query finished");
        let next_phase = q.next_phase(); // [fix, KAD-02] the phase of a continuation
        match q.info {
            QueryInfo::Bootstrap {
                peer,
                remaining,
                step,
            } => self.bootstrap_finished_k3(query_id, q.stats, peer, remaining, step, next_phase, Ghost(qv)), // [port, K7-1] verified

            QueryInfo::GetClosestPeers { key, mut step, .. } => {
                step.last = true;

                // [port, K3, I] the result is bound so that its segment can be logged (`ReportClosest`); [port, K3,
                // T9-call] `q.peers.into_peerinfos_iter().collect()` -> `collect_vec(peerinfos_k3(q.peers))`
                let peers: Vec<PeerInfo> = crate::ports::kad::shims::std_specs::collect_vec(crate::ports::kad::query::peerinfos_k3(q.peers));
                let ghost ps = peers@.map_values(|pi: PeerInfo| peer_rank(pi.peer_id)).to_set();
                proof {
                    let rs = peers@.map_values(|pi: PeerInfo| peer_rank(pi.peer_id));
                    lemma_query_cfg(self.queries, self.gqueries_of(), self.gcfg@);
                    if qv.is_disjoint() { // [port, K7-2] the union of the paths' results, every path ready (`ReportPaths`)
                        qv.lemma_paths_result(rs);
                        qv.lemma_finished_paths();
                        lemma_report_paths_ok(qv, mq, rs);
                    } else {
                        qv.lemma_peers_result(rs);
                    }
                }
                let ghost lb = self.glog@@;
                self.log_report_closest(Ghost(m), Ghost(ps));
                let ghost gev = Event::OutboundQueryProgressed { id: query_id, stats: q.stats,
                    result: QueryResult::GetClosestPeers(Ok(GetClosestPeersOk { key, peers })), step };
                proof { // [outputs, K3-10] the event is the report's output
                    assert(ps == crate::ports::kad::surface::outputs::ranks_of(peers@)) by {
                        assert(peers@.map_values(|pi: PeerInfo| peer_rank(pi.peer_id)) =~= peers@.map_values(|pi: PeerInfo| peer_rank(pi.peer_id)));
                    }
                    crate::ports::kad::surface::outputs::lemma_event_ok_witness(gev, self.glog@@, lb.len() as int + 3, spec::Output::Closest { query: m, peers: ps });
                }
                Some(Event::OutboundQueryProgressed {
                    id: query_id,
                    stats: q.stats,
                    result: QueryResult::GetClosestPeers(Ok(GetClosestPeersOk {
                        key,
                        peers,
                    })),
                    step,
                })
            }

            QueryInfo::GetProviders { mut step, .. } => {
                step.last = true;
                self.log_end_step(Ghost(m), Ghost(true)); // [port, K3, I]

                Some(Event::OutboundQueryProgressed {
                    id: query_id,
                    stats: q.stats,
                    result: QueryResult::GetProviders(Ok(
                        GetProvidersOk::FinishedWithNoAdditionalRecord {
                            // [port, K3, T9-call] `.collect()` -> `collect_vec`
                            closest_peers: crate::ports::kad::shims::std_specs::collect_vec(q.peers.into_peerids_iter()),
                        },
                    )),
                    step,
                })
            }

            QueryInfo::AddProvider {
                context,
                key,
                phase: AddProviderPhase::GetClosestPeers,
            } => {
                self.log_end_step(Ghost(m), Ghost(true)); // [port, K3, I] the lookup ends; the publication is `SendAddProvider` (D3)
                let provider_id = self.local_peer_id;
                // [port, K3, T9-call] `self.external_addresses.iter().cloned().collect()` -> the forward `external_addrs_k3`
                let external_addresses = crate::ports::kad::shims::libp2p_swarm::external_addrs_k3(&self.external_addresses);
                let info = QueryInfo::AddProvider {
                    context,
                    key,
                    phase: AddProviderPhase::AddProvider {
                        provider_id,
                        external_addresses,
                        get_closest_peers_stats: q.stats,
                    },
                };
                let ghost p0 = self.queries; // [port, K3, I]
                proof { lemma_query_cfg(self.queries, self.gqueries_of(), self.gcfg@); self.lemma_refile_pre(m, query_id); }
                self.queries
                    .continue_fixed(query_id, q.peers.into_peerids_iter(), info, next_phase); // [fix, KAD-02] the next phase
                proof {
                    lemma_refile(self.queries, p0, query_id, self.gqueries_of(), self.gcfg@);
                    lemma_puts_frame(p0, self.queries, self.gpending(), self.gpending(), self.gissued()); // [port, K3-5]
                    lemma_waits_refile(p0, self.queries, query_id, self.gpending()); // [port, K3-4b]
                    lemma_boot_ok(p0, self.bootstrap_status, self.queries, self.bootstrap_status); // [port, K7-1]
                    lemma_announce_frame(p0, self.queries, self.local_peer_id);
                }
                None
            }

            QueryInfo::AddProvider {
                context,
                key,
                phase:
                    AddProviderPhase::AddProvider {
                        get_closest_peers_stats,
                        ..
                    },
            } => match context {
                AddProviderContext::Publish => Some(Event::OutboundQueryProgressed {
                    id: query_id,
                    stats: get_closest_peers_stats.merge(q.stats),
                    result: QueryResult::StartProviding(Ok(AddProviderOk { key })),
                    step: ProgressStep::first_and_last(),
                }),
                AddProviderContext::Republish => Some(Event::OutboundQueryProgressed {
                    id: query_id,
                    stats: get_closest_peers_stats.merge(q.stats),
                    result: QueryResult::RepublishProvider(Ok(AddProviderOk { key })),
                    step: ProgressStep::first_and_last(),
                }),
            },

            QueryInfo::GetRecord {
                key,
                mut step,
                found_a_record,
                cache_candidates,
            } => {
                step.last = true;
                self.log_end_step(Ghost(m), Ghost(true)); // [port, K3, I]

                let results = if found_a_record {
                    Ok(GetRecordOk::FinishedWithNoAdditionalRecord { cache_candidates })
                } else {
                    Err(GetRecordError::NotFound {
                        key,
                        // [port, K3, T9-call] `.collect()` -> `collect_vec`
                        closest_peers: crate::ports::kad::shims::std_specs::collect_vec(q.peers.into_peerids_iter()),
                    })
                };
                Some(Event::OutboundQueryProgressed {
                    id: query_id,
                    stats: q.stats,
                    result: QueryResult::GetRecord(results),
                    step,
                })
            }

            QueryInfo::PutRecord {
                context,
                record,
                quorum,
                phase: PutRecordPhase::GetClosestPeers,
            } => {
                // [port, K3-5, I] the lookup issued no PUT_VALUE request (it looks up; `step_ok`)
                proof { Self::lemma_no_puts_yet(*self, m); }
                self.log_end_step(Ghost(m), Ghost(false)); // [port, K3, I] the lookup step ends; the publication step follows (D4)
                let info = QueryInfo::PutRecord {
                    context,
                    record,
                    quorum,
                    phase: PutRecordPhase::PutRecord {
                        success: vec![],
                        get_closest_peers_stats: q.stats,
                    },
                };
                proof {
                    let ghost gi = info;
                    if let QueryInfo::PutRecord { phase: PutRecordPhase::PutRecord { success, .. }, .. } = gi {
                        assert(success@ =~= Seq::<PeerId>::empty());
                    }
                    assert(acks_of(gi) =~= Set::<spec::PeerId>::empty());
                }
                let ghost p0 = self.queries; // [port, K3, I]
                proof { lemma_query_cfg(self.queries, self.gqueries_of(), self.gcfg@); self.lemma_refile_pre(m, query_id); }
                // [port, K3, I] the lookup's result is bound so that the publication's targets can be named
                let result = q.peers.into_peerids_iter();
                let ghost prem = result.remaining();
                proof { lemma_put_targets(qv, mq, self.gqueries_of()[m], prem, self.gcfg@); }
                self.queries
                    .continue_fixed(query_id, result, info, next_phase); // [fix, KAD-02] the next phase
                proof {
                    lemma_refile(self.queries, p0, query_id, self.gqueries_of(), self.gcfg@);
                    lemma_puts_frame(p0, self.queries, self.gpending(), self.gpending(), self.gissued()); // [port, K3-5]
                    lemma_waits_refile(p0, self.queries, query_id, self.gpending()); // [port, K3-4b]
                    lemma_boot_ok(p0, self.bootstrap_status, self.queries, self.bootstrap_status); // [port, K7-1]
                    lemma_announce_frame(p0, self.queries, self.local_peer_id);
                }
                None
            }

            QueryInfo::PutRecord {
                context,
                record,
                quorum,
                phase:
                    PutRecordPhase::PutRecord {
                        success,
                        get_closest_peers_stats,
                    },
            } => {
                // [port, K3, I] one segment: `ReportPut`, successful exactly when the quorum is met
                proof {
                    lemma_targets_len(success@); // each acknowledging peer once (`pq_ok`)
                    assert(mq.acks.len() >= mq.required <==> success.len() >= quorum.get()); // the quorum over the acknowledging peers
                }
                let ghost lb = self.glog@@;
                self.log_report_put(Ghost(m), Ghost(success.len() >= quorum.get()));
                // [outputs, K3-10] the report's output names the publication's key (`pq_ok`: the spec record is the code's)
                let ghost o = crate::ports::kad::query_log::put_output(m, mq, success.len() >= quorum.get());
                proof { assert(mq.kind matches spec::QueryKind::Put { record: r, .. } && r.key == crate::ports::kad::surface::views::key_view(record.key)); }
                // [port, K3, T3] the closure `mk_result` is inlined at its two uses; [K3-10] its result, the statistics and the
                // step are bound so that the event can be named in the proof
                match context {
                    PutRecordContext::Publish | PutRecordContext::Custom => {
                        let stats = get_closest_peers_stats.merge(q.stats);
                        let result = QueryResult::PutRecord(if success.len() >= quorum.get() {
                            Ok(PutRecordOk { key: record.key })
                        } else {
                            Err(PutRecordError::QuorumFailed { key: record.key, quorum, success })
                        });
                        let step = ProgressStep::first_and_last();
                        let ghost gev = Event::OutboundQueryProgressed { id: query_id, stats, result, step };
                        proof { crate::ports::kad::surface::outputs::lemma_event_ok_witness(gev, self.glog@@, lb.len() as int + 3, o); }
                        Some(Event::OutboundQueryProgressed { id: query_id, stats, result, step })
                    }
                    PutRecordContext::Republish => {
                        let stats = get_closest_peers_stats.merge(q.stats);
                        let result = QueryResult::RepublishRecord(if success.len() >= quorum.get() {
                            Ok(PutRecordOk { key: record.key })
                        } else {
                            Err(PutRecordError::QuorumFailed { key: record.key, quorum, success })
                        });
                        let step = ProgressStep::first_and_last();
                        let ghost gev = Event::OutboundQueryProgressed { id: query_id, stats, result, step };
                        proof { crate::ports::kad::surface::outputs::lemma_event_ok_witness(gev, self.glog@@, lb.len() as int + 3, o); }
                        Some(Event::OutboundQueryProgressed { id: query_id, stats, result, step })
                    }
                    PutRecordContext::Replicate => {
                        crate::ports::kad::shims::tracing::debug!(record=?record.key, "Record replicated");
                        None
                    }
                }
            }
        }
    }

    /// [port, K3] Before a query is filed again under its identifier: no query of the pool has it, and it is older
    /// than the next identifier.
    /// [port, K3-5] A query that looks up has issued no PUT_VALUE request (`step_ok`).
    proof fn lemma_no_puts_yet(b: Self, m: spec::QueryId)
        requires b.inv(), b.gqueries_of().contains_key(m), crate::protocol::Kademlia::lookup_defs::is_lookup(b.gqueries_of()[m]),
        ensures forall|seq: nat| #[trigger] b.gissued().contains_key(seq) && b.gissued()[seq].query == m ==> !(b.gissued()[seq].kind is Put),
    {
        crate::protocol::Kademlia::node_inv::lemma_log_node_ok(b.gcfg@, b.gid(), b.glog@@);
        let v = b.node_view();
        assert(v.queries.contains_key(m));
        assert(v.queries[m].kind == b.gqueries_of()[m].kind && v.queries[m].step == b.gqueries_of()[m].step);
        assert forall|seq: nat| #[trigger] b.gissued().contains_key(seq) && b.gissued()[seq].query == m implies !(b.gissued()[seq].kind is Put) by {
            assert(v.issued.contains_key(seq));
        }
    }

    proof fn lemma_refile_pre(&self, m: spec::QueryId, id: QueryId)
        requires id.idx() == m,
            query_inv(self.queries, self.gqueries_of(), self.gcfg@), self.queries.at(m) is None, self.gqueries_of().contains_key(m),
        ensures !self.queries.pool().contains_key(id), id.idx() < self.queries.spec_next_id(),
    {
        reveal(query_inv);
        self.queries.lemma_at(id);
    }

    /// [port, K7-1] The bootstrap arm of `query_timeout` (coupling.md §15 B2): the phase ends (`EndStep`); with a target
    /// left the query continues for it, otherwise the bootstrap ends. (A first phase that times out has no targets yet:
    /// the bootstrap ends without refreshing the buckets, as in the code.)
    #[verifier::spinoff_prover] // [port, K7-1] a separate solver
    fn bootstrap_timeout_k3(&mut self, query_id: QueryId, stats: QueryStats, peer: PeerId,
        remaining: Option<vec::IntoIter<kbucket::Key<PeerId>>>, step: ProgressStep, next_phase: usize, Ghost(qv): Ghost<Query>)
        -> (r: Option<Event>)
        requires
            next_phase == old(self).gqueries_of()[query_id.idx()].step + 1, // [fix, KAD-02]
            old(self).inv(), qv.spec_id() == query_id,
            qv.spec_info() == (QueryInfo::Bootstrap { peer, remaining, step }),
            // the phase has ended (`query_timeout` logged its `EndStep`) and reported no result
            old(self).gqueries_of().contains_key(query_id.idx()), old(self).queries.at(query_id.idx()) is None,
            !old(self).gqueries_of()[query_id.idx()].active, old(self).gqueries_of()[query_id.idx()].kind is FindNode,
            crate::protocol::Kademlia::lookup_defs::find_count(old(self).gqueries_of()[query_id.idx()]) == old(self).gcfg@.replication,
            !snode::reported(old(self).node_view(), query_id.idx()),
            !step.last,
            boot_room(old(self).queries, old(self).bootstrap_status),
        ensures self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            self.gsent == old(self).gsent, self.grecvd == old(self).grecvd, // [A24, KIO] no I/O: both records as they were
            r matches Some(e) ==> crate::ports::kad::surface::outputs::event_ok(e, self.log_of()), // [outputs, K3-10] (a bootstrap's: nothing to bind)
    {
        let mut remaining = remaining;
        let mut step = step;
        let ghost m = query_id.idx(); // [port, K7-1, I]
        proof { self.lemma_refile_pre(m, query_id); lemma_boot_room_pos(self.queries, self.bootstrap_status); }
                // [port, K7-1, T3] `remaining.as_ref().map(|r| r.len().saturating_sub(1) as u32)` -> a `match`; [T9-call]
                // `r.len()` -> the forward `into_iter_len_k3`
                let num_remaining = match &remaining {
                    Some(r) => Some(crate::ports::kad::shims::std_specs::into_iter_len_k3(r).saturating_sub(1) as u32),
                    None => None,
                };

                // Continue with the next bootstrap query if `remaining` is not empty.
                // [port, K7-1, T3] `remaining.take().and_then(|mut r| Some((r.next()?, r)))` -> nested `match`es (the
                // variable is not read after the `take`); [T9-call] `r.next()` -> the forward `next_target_k3` (KG36)
                let next = match remaining {
                    Some(mut r) => match crate::ports::kad::shims::std_specs::next_target_k3(&mut r) {
                        Some(t) => Some((t, r)),
                        None => None,
                    },
                    None => None,
                };
                if let Some((target, remaining)) = next
                {
                    let info = QueryInfo::Bootstrap {
                        peer: target.into_preimage(),
                        remaining: Some(remaining),
                        step: step.next(),
                    };
                    self.continue_phase_k3(query_id, target, info, next_phase, Ghost(qv));
                } else {
                    step.last = true;
                    let ghost st0 = self.bootstrap_status; // [port, K7-1, I]
                    self.bootstrap_status.on_finish();
                    proof { lemma_boot_back(self.queries, st0, self.queries, self.bootstrap_status, query_id); }
                }

                Some(Event::OutboundQueryProgressed {
                    id: query_id,
                    stats,
                    result: QueryResult::Bootstrap(Err(BootstrapError::Timeout {
                        peer,
                        num_remaining,
                    })),
                    step,
                })
    }

    /// [port, K3, I] Logs the end of a query the pool timed out, the pool not holding it: a publication reports its
    /// failure (`ReportPut { success: false }`), another active query ends (`EndStep { finish: true }`); a provider
    /// publication's second phase has ended in the spec already. Ghost state only; restores the invariant.
    fn log_timeout(&mut self, Ghost(m): Ghost<spec::QueryId>)
        requires
            old(self).inv(), old(self).queries.at(m) is None, old(self).gqueries_of().contains_key(m),
            old(self).gqueries_of()[m].kind is Put ==> old(self).gqueries_of()[m].active
                && old(self).gqueries_of()[m].acks.len() < old(self).gqueries_of()[m].required,
        ensures
            self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            *self == (Behaviour { glog: self.glog, ..*old(self) }),
            self.gissued() == old(self).gissued(),
            self.gnext_seq() == old(self).gnext_seq(),
            self.gmanual() == old(self).gmanual(),
            self.grec_of() == old(self).grec_of(), // [ghost-mirrors] no `Store` field in the segment
            self.gtouched() == old(self).gtouched(),
            // [port, K7-1] a lookup other than a publication ends without an output
            !(old(self).gqueries_of()[m].kind is Put) ==> self.goutputs() == old(self).goutputs()
                && self.gqueries_of() == old(self).gqueries_of().insert(m, spec::Query { active: false, ..old(self).gqueries_of()[m] }),
            // [outputs, K3-10] a publication's timeout reports its failure
            old(self).gqueries_of()[m].kind is Put ==> crate::ports::kad::surface::outputs::output_recorded(self.log_of(), old(self).log_of().len() as int + 3,
                |o: spec::Output| o == crate::ports::kad::query_log::put_output(m, old(self).gqueries_of()[m], false)),
    {
        let ghost id = self.gid();
        let ghost c = self.gcfg@;
        let ghost log0 = self.glog@@;
        let ghost mq = self.gqueries_of()[m];
        let ghost nq = spec::Query { active: false, ..mq };
        let ghost put = mq.kind is Put;
        proof {
            lemma_meta_update(self.queries, self.gqueries_of(), m, nq, c);
            if put {
                crate::ports::kad::query_log::lemma_report_put_log(c, id, log0, m, false, self.gnow@);
            } else if mq.active {
                crate::ports::kad::query_log::lemma_end_step_log(c, id, log0, m, true, self.gnow@);
            }
        }
        proof { let gl_to = if put { crate::ports::kad::query_log::report_put_log(id, log0, m, false, self.gnow@) }
            else if mq.active { crate::ports::kad::query_log::end_step_log(id, log0, m, true, self.gnow@) } else { log0 }; let gl_c = self.gcfg@; let gl_id = self.gid(); glog_to(self.glog.borrow_mut(), gl_c, gl_id, gl_to); } // [A21]
        proof { // [outputs, K3-10] the third write of a publication's report is the outputs, ending in its failure
            if put {
                let s = gl::replay(id, log0);
                let fs = seq![gl::Field::Pending(snode::cancel(s.pending, m)),
                    gl::Field::Queries(s.queries.insert(m, spec::Query { active: false, ..s.queries[m] })),
                    gl::Field::Outputs(s.outputs.push(crate::ports::kad::query_log::put_output(m, s.queries[m], false)))];
                crate::ports::kad::surface::outputs::lemma_local_seg_write(log0, self.gnow@, fs, snode::Step::ReportPut { query: m, success: false }, 2);
                assert(s.queries[m] == mq);
            }
        }
        // [ghost-mirrors] the replay's queries are the update (the segment's lemma)
        let ghost pend0 = old(self).gpending(); // [port, K3-5] the pending requests before this segment
        proof {
            lemma_puts_sub(self.queries, pend0, self.gpending(), self.gissued()); // [port, K3-5]
            if put || mq.active { lemma_waits_cancel(self.queries, pend0, m); } // [port, K3-4b]
        }
        proof {
            if !(put || mq.active) {
                assert(self.gqueries_of() == old(self).gqueries_of());
                assert(old(self).gqueries_of().insert(m, nq) =~= old(self).gqueries_of()) by {
                    reveal(query_inv);
                } // [port, K7-1] an inactive query is already ended
            }
        }
    }

    fn query_timeout(&mut self, query: Query) -> (r: Option<Event>)
        requires // [port, K3] contract: the pool has just removed `query`, its view frozen in its ghost record (§10)
            old(self).inv(), query.wf(), !query.spec_finished(),
            old(self).gqueries_of().contains_key(query.spec_id().idx()), old(self).queries.at(query.spec_id().idx()) is None,
            pq_ok(query, old(self).gqueries_of()[query.spec_id().idx()]),
            query_view(query, old(self).gqueries_of()[query.spec_id().idx()]) == old(self).gqueries_of()[query.spec_id().idx()],
            query.spec_info() is Bootstrap ==> boot_room(old(self).queries, old(self).bootstrap_status), // [port, K7-1]
            announced(query.spec_info(), old(self).local_peer_id),
            query.looks_up() && !(query.spec_info() is GetClosestPeers) ==> query.spec_num_results() == old(self).gcfg@.replication,
        ensures self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            self.gsent == old(self).gsent, self.grecvd == old(self).grecvd, // [A24, KIO] no I/O: both records as they were
            r matches Some(e) ==> crate::ports::kad::surface::outputs::event_ok(e, self.log_of()), // [outputs, K3-10]
    {
        let query_id = query.id();
        let ghost qv0 = query; // [port, K7-1, I]
        let ghost m = query_id.idx(); // [port, K3, I]
        let ghost mq = self.gqueries_of()[m];
        proof {
            // a publication that times out has not met its quorum (its acknowledgements are fewer than required)
            if mq.kind is Put {
                if let QueryInfo::PutRecord { phase, quorum, .. } = query.spec_info() {
                    vstd::std_specs::nonzero::axiom_nonzero_is_not_zero(quorum);
                    if let PutRecordPhase::PutRecord { success, .. } = phase {
                        lemma_targets_len(success@);
                    } else {
                        assert(mq.acks =~= Set::<spec::PeerId>::empty());
                    }
                }
                assert(mq.acks.len() < mq.required);
            }
        }
        let ghost outs0 = self.goutputs(); // [port, K7-1, I]
        proof { if query.spec_info() is Bootstrap { // [port, K7-1]
            self.lemma_phase_unreported(m, query); lemma_reported_outputs(self.node_view(), outs0, m);
        } }
        let ghost lb = self.glog@@; // [outputs, K3-10]
        self.log_timeout(Ghost(m)); // [port, K3, I]
        proof { if query.spec_info() is Bootstrap { lemma_reported_outputs(self.node_view(), outs0, m); } } // [port, K7-1]
        crate::ports::kad::shims::tracing::trace!(query=?query_id, "Query timed out");
        let next_phase = query.next_phase(); // [fix, KAD-02] the phase of a continuation
        match query.info {
            QueryInfo::Bootstrap {
                peer,
                remaining,
                step,
            } => self.bootstrap_timeout_k3(query_id, query.stats, peer, remaining, step, next_phase, Ghost(qv0)), // [port, K7-1] verified

            QueryInfo::AddProvider { context, key, .. } => Some(match context {
                AddProviderContext::Publish => Event::OutboundQueryProgressed {
                    id: query_id,
                    stats: query.stats,
                    result: QueryResult::StartProviding(Err(AddProviderError::Timeout { key })),
                    step: ProgressStep::first_and_last(),
                },
                AddProviderContext::Republish => Event::OutboundQueryProgressed {
                    id: query_id,
                    stats: query.stats,
                    result: QueryResult::RepublishProvider(Err(AddProviderError::Timeout { key })),
                    step: ProgressStep::first_and_last(),
                },
            }),

            QueryInfo::GetClosestPeers { key, mut step, .. } => {
                step.last = true;
                Some(Event::OutboundQueryProgressed {
                    id: query_id,
                    stats: query.stats,
                    result: QueryResult::GetClosestPeers(Err(GetClosestPeersError::Timeout {
                        key,
                        peers: crate::ports::kad::shims::std_specs::collect_vec(crate::ports::kad::query::peerinfos_k3(query.peers)), // [port, K3, T9-call]
                    })),
                    step,
                })
            }

            QueryInfo::PutRecord {
                record,
                quorum,
                context,
                phase,
            } => {
                let err = Err(PutRecordError::Timeout {
                    key: record.key,
                    quorum,
                    success: match phase {
                        PutRecordPhase::GetClosestPeers => vec![],
                        PutRecordPhase::PutRecord { ref success, .. } => success.clone(),
                    },
                });
                // [outputs, K3-10] the timeout's report is the publication's failure, naming its key (`pq_ok`)
                let ghost o = crate::ports::kad::query_log::put_output(m, mq, false);
                proof { assert(mq.kind matches spec::QueryKind::Put { record: r, .. } && r.key == crate::ports::kad::surface::views::key_view(record.key)); }
                match context {
                    PutRecordContext::Publish | PutRecordContext::Custom => {
                        let step = ProgressStep::first_and_last(); // [K3-10] bound so that the event can be named in the proof
                        let ghost gev = Event::OutboundQueryProgressed { id: query_id, stats: query.stats, result: QueryResult::PutRecord(err), step };
                        proof { crate::ports::kad::surface::outputs::lemma_event_ok_witness(gev, self.glog@@, lb.len() as int + 3, o); }
                        Some(Event::OutboundQueryProgressed {
                            id: query_id,
                            stats: query.stats,
                            result: QueryResult::PutRecord(err),
                            step,
                        })
                    }
                    PutRecordContext::Republish => {
                        let step = ProgressStep::first_and_last(); // [K3-10]
                        let ghost gev = Event::OutboundQueryProgressed { id: query_id, stats: query.stats, result: QueryResult::RepublishRecord(err), step };
                        proof { crate::ports::kad::surface::outputs::lemma_event_ok_witness(gev, self.glog@@, lb.len() as int + 3, o); }
                        Some(Event::OutboundQueryProgressed {
                            id: query_id,
                            stats: query.stats,
                            result: QueryResult::RepublishRecord(err),
                            step,
                        })
                    }
                    PutRecordContext::Replicate => match phase {
                        PutRecordPhase::GetClosestPeers => {
                            crate::ports::kad::shims::tracing::warn!(
                                "Locating closest peers for replication failed: {:?}",
                                err
                            );
                            None
                        }
                        PutRecordPhase::PutRecord { .. } => {
                            crate::ports::kad::shims::tracing::debug!("Replicating record failed: {:?}", err);
                            None
                        }
                    },
                }
            }

            QueryInfo::GetRecord { key, mut step, .. } => {
                step.last = true;

                Some(Event::OutboundQueryProgressed {
                    id: query_id,
                    stats: query.stats,
                    result: QueryResult::GetRecord(Err(GetRecordError::Timeout { key })),
                    step,
                })
            }

            QueryInfo::GetProviders { key, mut step, .. } => {
                step.last = true;

                Some(Event::OutboundQueryProgressed {
                    id: query_id,
                    stats: query.stats,
                    result: QueryResult::GetProviders(Err(GetProvidersError::Timeout {
                        key,
                        closest_peers: crate::ports::kad::shims::std_specs::collect_vec(query.peers.into_peerids_iter()), // [port, K3, T9-call]
                    })),
                    step,
                })
            }
        }
    }

    /// [port, K3, T13-shell] The periodic jobs of `NetworkBehaviour::poll`, verbatim. [K3-7] Verified (coupling.md §13):
    /// a record job's removals are logged (`Expire`), a job's emissions start publications.
    #[verifier::spinoff_prover] // [port, K3-7] a separate solver
    fn run_jobs_k3(&mut self, cx: &mut Context<'_>, now: Instant)
        requires old(self).inv(), crate::ports::kad::shims::web_time::clock_reading(now), // [port, K3-7] contract
            old(self).gnow@ == crate::ports::kad::surface::views::time_of(now),
        ensures self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), self.gnow == old(self).gnow, // [H] the log only grows
            self.gsent == old(self).gsent, self.grecvd == old(self).grecvd, // [A24, KIO] no I/O: both records as they were
    {
        // Calculate the available capacity for queries triggered by background jobs.
        let mut jobs_query_capacity = JOBS_MAX_QUERIES.saturating_sub(self.queries.size());

        // Run the periodic provider announcement job.
        if let Some(mut job) = self.add_provider_job.take() {
            let num = usize::min(JOBS_MAX_NEW_QUERIES, jobs_query_capacity);
            for i in 0..num
                invariant_except_break num <= jobs_query_capacity, // [port, K3-7]
                invariant // [port, K3-7]
                    self.gsent == old(self).gsent, self.grecvd == old(self).grecvd, // [A24, KIO] no I/O in the loop
                    self.inv(), self.add_provider_job is None, gl::log_grows(old(self).log_of(), self.log_of()), job.wf(), job.own_snapshot(self.store.owner_rank()),
                    crate::ports::kad::shims::web_time::clock_reading(now), self.gnow@ == crate::ports::kad::surface::views::time_of(now),
            {
                let ghost b1 = *self; // [port, K3-7, I]
                proof { reveal(own_ok); }
                if let Poll::Ready(r) = job.poll(cx, &mut self.store, now) {
                    proof { Self::lemma_store_frame(b1, *self); } // [port, K3-7] the store's views stay
                    // [fix, KAD-04] case B: the job hands out a copy only while the node still provides the key (KG32 before)
                    self.start_add_provider(r.key, AddProviderContext::Republish)
                } else {
                    proof { Self::lemma_store_frame(b1, *self); } // [port, K3-7]
                    jobs_query_capacity -= i;
                    break;
                }
            }
            self.add_provider_job = Some(job);
        }

        // Run the periodic record replication / publication job.
        if let Some(mut job) = self.put_record_job.take() {
            let num = usize::min(JOBS_MAX_NEW_QUERIES, jobs_query_capacity);
            for _ in 0..num
                invariant // [port, K3-7]
                    self.gsent == old(self).gsent, self.grecvd == old(self).grecvd, // [A24, KIO] no I/O in the loop
                    self.inv(), self.put_record_job is None, gl::log_grows(old(self).log_of(), self.log_of()), job.wf(),
                    self.add_provider_job == old(self).add_provider_job || self.add_provider_job matches Some(_),
                    crate::ports::kad::shims::web_time::clock_reading(now), self.gnow@ == crate::ports::kad::surface::views::time_of(now),
            {
                let ghost b1 = *self; // [port, K3-7, I]
                if let Poll::Ready(r) = job.poll(cx, &mut self.store, now) {
                    self.log_job_removals(Ghost(b1), Ghost(now)); // [port, K3-7, I] the snapshot copies it removed: `Expire`
                    // [port, K3-7] the record is the stored one ([fix, KAD-04] case D: the job checks it; KG33 before)
                    proof {
                        lemma_still_stored(self.store.records_view(), self.grec_of(), r);
                        assert(self.node_view().store =~= store_view(self.store.records_view(), self.grec_of()));
                    }
                    let context =
                        if r.publisher.as_ref() == Some(self.kbuckets.local_key().preimage()) {
                            PutRecordContext::Republish
                        } else {
                            PutRecordContext::Replicate
                        };
                    self.start_put_record(r, Quorum::All, context)
                } else {
                    self.log_job_removals(Ghost(b1), Ghost(now)); // [port, K3-7, I]
                    break;
                }
            }
            self.put_record_job = Some(job);
        }

    }

    /// [port, K3-7] A job's poll that kept the store's views keeps the invariant (the store is no other part of it).
    proof fn lemma_store_frame(b0: Self, b1: Self)
        requires b0.inv(), b1 == (Behaviour { store: b1.store, ..b0 }),
            b1.store.records_view() == b0.store.records_view(), b1.store.providers_view() == b0.store.providers_view(),
            b1.store.owner_rank() == b0.store.owner_rank(),
        ensures b1.inv(), b1.node_view() == b0.node_view(),
    {
        assert(b1.node_view() == b0.node_view());
    }

    /// [port, K3-7, I] Logs the record job's removals since the state `b0` (`job_removed`: the store lost the keys of
    /// the snapshot copies it found expired): one `Expire` per key still stored. Ghost state only; restores the
    /// invariant.
    fn log_job_removals(&mut self, Ghost(b0): Ghost<Self>, Ghost(now): Ghost<Instant>)
        requires
            b0.inv(), b0.gnow@ == crate::ports::kad::surface::views::time_of(now),
            *old(self) == (Behaviour { store: old(self).store, ..b0 }),
            old(self).store.providers_view() == b0.store.providers_view(), old(self).store.owner_rank() == b0.store.owner_rank(),
            exists|rm: Seq<Record>| #[trigger] crate::ports::kad::jobs::job_removed(b0.store.records_view(),
                old(self).store.records_view(), rm, now),
        ensures
            self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            *self == (Behaviour { glog: self.glog, ..*old(self) }),
    {
        let ghost rm = choose|rm: Seq<Record>| #[trigger] crate::ports::kad::jobs::job_removed(b0.store.records_view(),
            self.store.records_view(), rm, now);
        let ghost l = lemma_job_expires(b0.gcfg@, b0.gid(), b0.glog@@, b0.gnow@, b0.store.records_view(), b0.grec_of(), rm, now);
        proof { let gl_to = l; let gl_c = self.gcfg@; let gl_id = self.gid(); glog_to(self.glog.borrow_mut(), gl_c, gl_id, gl_to); } // [A21]
        proof {
            lemma_grec_of(*self, b0.grec_of()); // [ghost-mirrors] the provenance of what stays is b0's
            assert(self.node_view().store =~= store_view(self.store.records_view(), self.grec_of()));
            assert(b0.node_view().store =~= store_view(b0.store.records_view(), b0.grec_of()));
            assert(self.node_view() == (snode::Node { store: store_view(crate::ports::kad::jobs::remove_recs(b0.store.records_view(), rm), b0.grec_of()), ..b0.node_view() }));
        }
    }

    /// Starts an iterative `ADD_PROVIDER` query for the given key.
    /// [port, K3-7] contract: as `start_providing`'s query, `StartQuery` (a lookup of the key) and the seeds
    #[verifier::spinoff_prover] // [port, K3-7] a separate solver
    fn start_add_provider(&mut self, key: record::Key, context: AddProviderContext)
        requires old(self).inv(),
            // [port, K3-7] the node provides the key (the job's call site: [fix, KAD-04] the job checks it; KG32 before)
            old(self).store.providers_view().contains_key((crate::ports::kad::surface::views::key_view(key), old(self).gid())),
        ensures self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), self.gnow == old(self).gnow, self.add_provider_job == old(self).add_provider_job, // [H] the log only grows
            self.gsent == old(self).gsent, self.grecvd == old(self).grecvd, // [A24, KIO] no I/O: both records as they were
            self.put_record_job == old(self).put_record_job,
            self.store.owner_rank() == old(self).store.owner_rank(), // [fix, KAD-04]
    {
        self.catch_up(); // [port, K3-7, I]
        let ghost log1 = self.glog@@;
        let ghost t0 = self.kbuckets;
        let ghost v1 = self.node_view();
        let ghost p0 = self.queries;
        let ghost kv = crate::ports::kad::surface::views::key_view(key);
        let info = QueryInfo::AddProvider {
            context,
            key: key.clone(),
            phase: AddProviderPhase::GetClosestPeers,
        };
        let target = kbucket::Key::new(key);
        let peers = self.kbuckets.closest_keys(&target);
        let ghost rem = peers.remaining();
        proof {
            lemma_query_cfg(self.queries, gl::replay(peer_rank(self.local_peer_id), self.glog@@).queries /* [ghost-mirrors] gqueries_of(), field-wise: `peers` borrows the table */, self.gcfg@);
            assert(crate::ports::kad::shims::std_specs::into_iter_remaining::<kbucket::Key<PeerId>, _>(peers) == rem);
            assert(forall|i: int| 0 <= i < rem.len() ==> kbucket::honest_key(#[trigger] rem[i]));
        }
        // [port, K3-7, I] the result is bound so that the iterator's segments can be logged
        let id = self.queries.add_iter_closest(target.clone(), peers, info);
        let ghost cs = self.queries.pool()[id].cands();
        proof {
            lemma_seeds_of(rem, self.kbuckets);
            assert(seeds_ok(seeds_of(rem), cs, self.kbuckets));
        }
        let ghost seeds = choose|sq: Seq<spec::PeerId>| seeds_ok(sq, cs, self.kbuckets);
        proof { lemma_fresh_paths(self.queries.pool()[id]); } // [port, K7-2]
        self.log_new_query(Ghost(log1), Ghost(t0), Ghost(v1), Ghost(p0), Ghost(id),
            Ghost(spec::QueryKind::FindNode { key: kv, count: self.gcfg@.replication }), Ghost(0), Ghost(seeds)); // [port, K3-7, I]
    }

    /// Starts an iterative `PUT_VALUE` query for the given record.
    /// [port, K3-7] contract: `StartQuery` for a publication of the stored record under the key (its provenance, `grec`)
    /// with the record's deadline, and the seeds
    #[verifier::spinoff_prover] // [port, K3-7] a separate solver
    fn start_put_record(&mut self, record: Record, quorum: Quorum, context: PutRecordContext)
        requires old(self).inv(),
            // [port, K3-7] the record is the stored one under its key, with a deadline no later (the job's call site:
            // KG33, KAD-04 case D)
            snode::query_record_source(old(self).node_view(),
                crate::ports::kad::surface::views::record_view(record, old(self).grec_of()[crate::ports::kad::surface::views::key_view(record.key)])),
        ensures self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), self.gnow == old(self).gnow, self.add_provider_job == old(self).add_provider_job, // [H] the log only grows
            self.gsent == old(self).gsent, self.grecvd == old(self).grecvd, // [A24, KIO] no I/O: both records as they were
            self.put_record_job == old(self).put_record_job,
    {
        self.catch_up(); // [port, K3-7, I]
        let ghost log1 = self.glog@@;
        let ghost t0 = self.kbuckets;
        let ghost v1 = self.node_view();
        let ghost p0 = self.queries;
        let ghost kv = crate::ports::kad::surface::views::key_view(record.key);
        let ghost rv = crate::ports::kad::surface::views::record_view(record, self.grec_of()[kv]);
        let quorum = quorum.eval(self.queries.config().replication_factor);
        let target = kbucket::Key::new(record.key.clone());
        let peers = self.kbuckets.closest_keys(&target);
        let ghost rem = peers.remaining();
        let info = QueryInfo::PutRecord {
            record,
            quorum,
            context,
            phase: PutRecordPhase::GetClosestPeers,
        };
        proof {
            lemma_query_cfg(self.queries, gl::replay(peer_rank(self.local_peer_id), self.glog@@).queries /* [ghost-mirrors] gqueries_of(), field-wise: `peers` borrows the table */, self.gcfg@);
            assert(crate::ports::kad::shims::std_specs::into_iter_remaining::<kbucket::Key<PeerId>, _>(peers) == rem);
            assert(forall|i: int| 0 <= i < rem.len() ==> kbucket::honest_key(#[trigger] rem[i]));
        }
        // [port, K3-7, I] the result is bound so that the iterator's segments can be logged
        let id = self.queries.add_iter_closest(target.clone(), peers, info);
        let ghost cs = self.queries.pool()[id].cands();
        proof {
            lemma_seeds_of(rem, self.kbuckets);
            assert(seeds_ok(seeds_of(rem), cs, self.kbuckets));
            lemma_query_cfg(p0, self.gqueries_of(), self.gcfg@);
            assert(spec::quorum_ok(self.gcfg@, None, quorum.get() as nat));
            // the start's guard: the record is the one stored under its key, with a deadline no later (the precondition)
            assert(v1.store == old(self).node_view().store);
            assert(snode::query_record_source(v1, rv));
        }
        let ghost seeds = choose|sq: Seq<spec::PeerId>| seeds_ok(sq, cs, self.kbuckets);
        proof { lemma_fresh_paths(self.queries.pool()[id]); } // [port, K7-2]
        self.log_new_query(Ghost(log1), Ghost(t0), Ghost(v1), Ghost(p0), Ghost(id),
            Ghost(spec::QueryKind::Put { record: rv, targets: None }), Ghost(quorum.get() as nat), Ghost(seeds)); // [port, K3-7, I]
    }

    /// [port, K3, T13-shell] The applied-candidate arm of `NetworkBehaviour::poll`, verbatim: it reports a candidate the
    /// table applied, walking to its bucket (which applies that bucket's candidate in turn). Trusted for what it
    /// states, including that `expect("Self to never be applied from pending.")` never fires: an applied candidate was
    /// a table entry, and the table never holds the local key (`table_wf`).
    #[verifier::external_body]
    fn applied_event_k3(&mut self, entry: kbucket::AppliedPending<kbucket::Key<PeerId>, Addresses>) -> (r: Poll<ToSwarm<Event, HandlerIn>>)
        ensures
            old(self).walked(&Behaviour { queued_events: old(self).queued_events, ..*self }),
            // [outputs] it queues one event, no message to the handler, and returns an event: nothing for the wire
            self.queued_events@.len() == old(self).queued_events@.len() + 1,
            forall|i: int| 0 <= i < old(self).queued_events@.len() ==> #[trigger] self.queued_events@[i] == old(self).queued_events@[i],
            !(self.queued_events@.last() is NotifyHandler), !(self.queued_events@.last() is GenerateEvent),
            r matches Poll::Ready(ToSwarm::GenerateEvent(e)) && e is RoutingUpdated,
    {
        let kbucket::Node { key, value } = entry.inserted;
        let peer_id = key.into_preimage();
        self.queued_events
            .push_back(ToSwarm::NewExternalAddrOfPeer {
                peer_id,
                address: value.first().clone(),
            });
        let event = Event::RoutingUpdated {
            bucket_range: self
                .kbuckets
                .bucket(&key)
                .map(|b| b.range())
                .expect("Self to never be applied from pending."),
            peer: peer_id,
            is_new_peer: true,
            addresses: value,
            old_peer: entry.evicted.map(|n| n.key.into_preimage()),
        };
        return Poll::Ready(ToSwarm::GenerateEvent(event));
    }

    /// [port, K3, T13-shell] The body of `NetworkBehaviour::poll` (a trait method takes no precondition; the invariant
    /// holds whenever the swarm calls in, every entry point's verified body keeping it).
    #[verifier::exec_allows_no_decreases_clause]
    #[verifier::spinoff_prover]
    fn poll_k3(&mut self, cx: &mut Context<'_>) -> (r: Poll<ToSwarm<Event, HandlerIn>>)
        requires old(self).inv(),
        ensures
            self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            // [A24, KIO] the requests of the queries that ran are handed out (queued, or parked for a dial), each
            // with its packet; nothing is handed in
            crate::ports::kad::surface::io::sent_some(old(self).sent_of(), self.sent_of()),
            // [contract-framework 8.6] against the log: every message handed out here is a `Send` the log holds
            crate::ports::kad::surface::io::sent_step(self.gid(), old(self).sent_of(), self.sent_of(), self.log_of()),
            crate::protocol::ghost_log_io::recvd_same(old(self).recvd_of(), self.recvd_of()),
            // [outputs] what the swarm sends from the result, the log records (coupling.md §3.1's emission rule)
            r matches Poll::Ready(ToSwarm::NotifyHandler { peer_id, event, .. })
                ==> crate::ports::kad::surface::transport::sent_ok(self.gid(), self.log_of(), peer_id, event),
            // [outputs, K3-10] what the swarm hands the application from the result, the log records as an output
            r matches Poll::Ready(ToSwarm::GenerateEvent(e)) ==> crate::ports::kad::surface::outputs::event_ok(e, self.log_of()),
    {
        broadcast use crate::ports::kad::surface::io::lemma_sent_step; // [8.6] the step's send half, from `inv`'s `tx_ok`
        let now = Instant::now();
        self.gnow = Ghost(crate::ports::kad::surface::views::time_of(now)); // [port, K3, I] the poll's reading

        self.run_jobs_k3(cx, now); // [port, K3, T13-shell] the periodic jobs (KG24)

        // Poll bootstrap periodically and automatically.
        // [port, T3-edition] let chain (edition 2024) -> nested `if`, same evaluation order
        let ghost st0 = self.bootstrap_status; // [port, K7-1]
        let polled = self.bootstrap_status.poll_next_bootstrap(cx);
        proof { lemma_boot_ok(self.queries, st0, self.queries, self.bootstrap_status); } // [port, K7-1]
        if let Poll::Ready(()) = polled { // [port, K7-1, T3] the poll's result bound first, for the proof between
            if let Err(e) = self.bootstrap() {
            crate::ports::kad::shims::tracing::warn!("Failed to trigger bootstrap: {e}");
            }
        }

        proof { crate::ports::kad::surface::io::lemma_sent_some_same(self.gsent@@); } // [A24, KIO] nothing handed out so far
        loop
            invariant self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), crate::ports::kad::shims::web_time::clock_reading(now), crate::ports::kad::surface::io::sent_some(old(self).gsent@@, self.gsent@@), self.grecvd@@ == old(self).grecvd@@, // [A24, KIO]
        {
            // Drain queued events first.
            let ghost qb = self.queued_events@; // [outputs]
            if let Some(event) = self.queued_events.pop_front() {
                proof { lemma_queue_pop(qb, self.queued_events@, self.gid(), self.glog@@); } // [outputs] the head was recorded
                proof { self.lemma_exec_io(); crate::ports::kad::surface::io::lemma_sent_step(self.gid(), old(self).sent_of(), self.sent_of(), self.log_of()); } // [8.6]
                return Poll::Ready(event);
            }

            // Drain applied pending entries from the routing table.
            let ghost bt = *self; // [port, K3, I]
            if let Some(entry) = self.kbuckets.take_applied_pending() {
                proof { bt.lemma_walked_inv(self); }
                let ghost b1 = *self; // [port, K3, I]
                let r = self.applied_event_k3(entry); // [port, K3, T13-shell]
                proof {
                    b1.lemma_walked_inv(&Behaviour { queued_events: b1.queued_events, ..*self });
                    lemma_queue_extend(b1.queued_events@, self.queued_events@, self.gid(), self.glog@@, self.glog@@); // [outputs]
                }
                proof { self.lemma_exec_io(); crate::ports::kad::surface::io::lemma_sent_step(self.gid(), old(self).sent_of(), self.sent_of(), self.log_of()); } // [8.6]
                return r;
            }

            proof { bt.lemma_walked_inv(self); }

            // Look for a finished query.
            loop
                invariant self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), crate::ports::kad::shims::web_time::clock_reading(now), crate::ports::kad::surface::io::sent_some(old(self).gsent@@, self.gsent@@), self.grecvd@@ == old(self).grecvd@@, // [A24, KIO]
            {
                self.gnow = Ghost(crate::ports::kad::surface::views::time_of(now)); // [port, K3, I] the poll's reading
                proof { lemma_query_cfg(self.queries, self.gqueries_of(), self.gcfg@); self.queries.lemma_wf_ids(); }
                let ghost b0 = *self; // [port, K3, I]
                match self.queries.poll(now) {
                    QueryPoolState::Finished(q) => {
                        self.log_removed(Ghost(b0), Ghost(q)); // [port, K3, I]
                        if let Some(event) = self.query_finished(q) {
                            proof { self.lemma_exec_io(); crate::ports::kad::surface::io::lemma_sent_step(self.gid(), old(self).sent_of(), self.sent_of(), self.log_of()); } // [8.6]
                            return Poll::Ready(ToSwarm::GenerateEvent(event));
                        }
                    }
                    QueryPoolState::Timeout(q) => {
                        self.log_removed(Ghost(b0), Ghost(q)); // [port, K3, I]
                        if let Some(event) = self.query_timeout(q) {
                            proof { self.lemma_exec_io(); crate::ports::kad::surface::io::lemma_sent_step(self.gid(), old(self).sent_of(), self.sent_of(), self.log_of()); } // [8.6]
                            return Poll::Ready(ToSwarm::GenerateEvent(event));
                        }
                    }
                    QueryPoolState::Waiting(Some((query, peer_id))) => {
                        let ghost qv = *query; // [port, K3, I]
                        let ghost pid = peer_id;
                        proof { lemma_pool_pq_ok(b0.queries, b0.gqueries_of(), b0.gcfg@, qv.spec_id()); }
                        let event = query.info.to_request(query.request_id()); // [fix, KAD-02] `query.id()` -> with its phase
                        let ghost ev = event;
                        // TODO: AddProvider requests yield no response, so the query completes
                        // as soon as all requests have been sent. However, the handler should
                        // better emit an event when the request has been sent (and report
                        // an error if sending fails), instead of immediately reporting
                        // "success" somewhat prematurely here.
                        if let QueryInfo::AddProvider {
                            phase: AddProviderPhase::AddProvider { .. },
                            ..
                        } = &query.info
                        {
                            query.on_success_collected(&peer_id, vec![]); // [port, K3, T13-shell] `on_success` over no peers
                        }
                        let ghost q1 = *query; // [port, K3, I]

                        // [fix, KAD-15] An announcement goes out only while the node still provides the key: after
                        // `stop_providing`, a running publication of the key announces nothing more (upstream kept
                        // announcing). The publication itself runs to its end as before.
                        let sends = match &query.info {
                            QueryInfo::AddProvider { key, phase: AddProviderPhase::AddProvider { .. }, .. } =>
                                crate::ports::kad::jobs::provides_k3(&self.store, self.kbuckets.local_key().preimage(), key),
                            _ => true,
                        };
                        // [SR] The step is logged (`log_sent`, ghost) in each branch, so that in the branch that hands the
                        // request to the handler the record comes first. The executable statements are as they were.
                        if !sends {
                            let ghost q2 = *query; // [port, K3, I]
                            proof {
                                QueryPool::lemma_views_frame(q2, q1);
                                qv.lemma_cands_lookup(); q1.lemma_cands_lookup(); q2.lemma_cands_lookup(); // [port, K7-2]
                                assert(q2.same_paths(&qv));
                                assert forall|id: QueryId| #[trigger] self.queries.pool().contains_key(id) implies self.queries.pool()[id].wf()
                                    && self.queries.pool()[id].spec_id() == id && id.idx() < self.queries.spec_next_id() by {
                                    assert(b0.queries.pool().contains_key(id));
                                }
                                self.queries.lemma_wf_of();
                            }
                            self.log_sent(Ghost(b0), Ghost(qv.spec_id()), Ghost(qv), Ghost(pid), Ghost(ev), Ghost(now), Ghost(sends)); // [port, K3, I]
                        } else if self.connected_peers.contains(&peer_id) {
                            let ghost q2 = *query; // [port, K3, I]
                            proof {
                                QueryPool::lemma_views_frame(q2, q1);
                                qv.lemma_cands_lookup(); q1.lemma_cands_lookup(); q2.lemma_cands_lookup(); // [port, K7-2]
                                assert(q2.same_paths(&qv));
                                assert forall|id: QueryId| #[trigger] self.queries.pool().contains_key(id) implies self.queries.pool()[id].wf()
                                    && self.queries.pool()[id].spec_id() == id && id.idx() < self.queries.spec_next_id() by {
                                    assert(b0.queries.pool().contains_key(id));
                                }
                                self.queries.lemma_wf_of();
                            }
                            let ghost lg0 = self.glog@@; // [A24, KIO] the log before the step's segment
                            self.log_sent(Ghost(b0), Ghost(qv.spec_id()), Ghost(qv), Ghost(pid), Ghost(ev), Ghost(now), Ghost(sends)); // [port, K3, I]
                            // [A24, KIO] the packet of this step's own `Send`, which the send record takes with the request
                            let ghost gp = choose|p: spec::Packet| #[trigger] crate::ports::kad::surface::io::send_rec(self.gid(), self.glog@@, pid, ev, p)
                                && crate::ports::kad::surface::io::new_send(lg0, self.glog@@, p);
                            // [SR] the request is recorded (its step certified); now it is handed out
                            let ghost gid0 = self.gid();
                            let ghost qe0 = self.queued_events@;
                            let ghost gs0 = self.gsent@@; // [A24, KIO]
                            hand_out(&mut self.queued_events, &self.glog, Tracked(self.gsent.borrow_mut()), ToSwarm::NotifyHandler {   // [port, SR] `self.queued_events.push_back`
                                peer_id,
                                event,
                                handler: NotifyHandler::Any,
                            }, Ghost(gid0), Ghost(gp));
                            proof { lemma_queue_extend(qe0, self.queued_events@, self.gid(), self.glog@@, self.glog@@); } // [outputs]
                            proof { crate::ports::kad::surface::io::lemma_sent_some_more(old(self).gsent@@, gs0, self.gsent@@, (pid, ev, gp)); } // [A24, KIO]
                        } else if &peer_id != self.kbuckets.local_key().preimage() {
                            query.pending_rpcs.push((peer_id, event));
                            self.queued_events.push_back(ToSwarm::Dial {
                                opts: DialOpts::peer_id(peer_id).build(),
                            });
                            let ghost q2 = *query; // [port, K3, I]
                            proof {
                                QueryPool::lemma_views_frame(q2, q1);
                                qv.lemma_cands_lookup(); q1.lemma_cands_lookup(); q2.lemma_cands_lookup(); // [port, K7-2]
                                assert(q2.same_paths(&qv));
                                assert forall|id: QueryId| #[trigger] self.queries.pool().contains_key(id) implies self.queries.pool()[id].wf()
                                    && self.queries.pool()[id].spec_id() == id && id.idx() < self.queries.spec_next_id() by {
                                    assert(b0.queries.pool().contains_key(id));
                                }
                                self.queries.lemma_wf_of();
                            }
                            let ghost lg0 = self.glog@@; // [A24, KIO] the log before the step's segment
                            self.log_sent(Ghost(b0), Ghost(qv.spec_id()), Ghost(qv), Ghost(pid), Ghost(ev), Ghost(now), Ghost(sends)); // [port, K3, I]
                            // [A24, KIO] the parked request crosses to the send record, with the packet of this step's own `Send`: a new
                            // connection's handler is given it (`preload_new_handler`)
                            proof {
                                let gp = choose|p: spec::Packet| #[trigger] crate::ports::kad::surface::io::send_rec(self.gid(), self.glog@@, pid, ev, p)
                                    && crate::ports::kad::surface::io::new_send(lg0, self.glog@@, p);
                                let gid0 = self.gid();
                                let gs0 = self.gsent@@;
                                let lg1 = self.glog@@;
                                park_recorded(self.gsent.borrow_mut(), gid0, lg1, pid, ev, gp);
                                crate::ports::kad::surface::io::lemma_sent_some_more(old(self).gsent@@, gs0, self.gsent@@, (pid, ev, gp));
                            }
                        } else {
                            let ghost q2 = *query; // [port, K3, I]
                            proof {
                                QueryPool::lemma_views_frame(q2, q1);
                                qv.lemma_cands_lookup(); q1.lemma_cands_lookup(); q2.lemma_cands_lookup(); // [port, K7-2]
                                assert(q2.same_paths(&qv));
                                assert forall|id: QueryId| #[trigger] self.queries.pool().contains_key(id) implies self.queries.pool()[id].wf()
                                    && self.queries.pool()[id].spec_id() == id && id.idx() < self.queries.spec_next_id() by {
                                    assert(b0.queries.pool().contains_key(id));
                                }
                                self.queries.lemma_wf_of();
                            }
                            self.log_sent(Ghost(b0), Ghost(qv.spec_id()), Ghost(qv), Ghost(pid), Ghost(ev), Ghost(now), Ghost(sends)); // [port, K3, I]
                        }
                    }
                    QueryPoolState::Waiting(None) | QueryPoolState::Idle => {
                        self.log_advanced(Ghost(b0)); // [port, K3, I]
                        break
                    }
                }
            }

            // No immediate event was produced as a result of a finished query.
            // If no new events have been queued either, signal `NotReady` to
            // be polled again later.
            // [port, K3, T9-call] `self.queued_events.is_empty()` -> the forward `vec_deque_is_empty`
            if crate::ports::kad::shims::std_specs::vec_deque_is_empty(&self.queued_events) {
                // [port, K3, T9-call] `cx.waker().clone()` -> the forward `waker_k3`
                self.no_events_waker = Some(crate::ports::kad::shims::std_specs::waker_k3(cx));

                proof { self.lemma_exec_io(); crate::ports::kad::surface::io::lemma_sent_step(self.gid(), old(self).sent_of(), self.sent_of(), self.log_of()); } // [8.6]
                return Poll::Pending;
            }
        }
    }

    /// Processes a record received from a peer.
    fn record_received(
        &mut self,
        source: PeerId,
        connection: ConnectionId,
        request_id: RequestId,
        mut record: Record,
        Ghost(tok): Ghost<crate::ports::kad::surface::inputs::Input>,
    )
        requires old(self).inv(), // [port, K3] contract
            old(self).handed(tok), // [A24, KIO] the entry crossed the event: it is the receive record's last
            tok == (source, HandlerEvent::PutRecord { record, request_id }), // [IOMatch-in] the event
        ensures self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            crate::ports::kad::surface::inputs::rx_new(self.gid(), tok, old(self).log_of(), self.log_of()), // [8.6] what it consumes, the event handed in reads as
            // [A24, KIO] the echo, if the record is taken, is handed out; nothing is handed in here
            crate::ports::kad::surface::io::sent_some(old(self).gsent@@, self.gsent@@), self.grecvd == old(self).grecvd,
    {
        broadcast use crate::ports::kad::surface::inputs::group_rx; // [8.6]
        proof { crate::ports::kad::surface::io::lemma_sent_some_same(self.gsent@@); } // [A24, KIO] nothing handed out so far
        // [port, K3, I] the PUT_VALUE packet the handler delivered (KG2), and the wire record it carries
        let ghost v0 = self.node_view();
        let ghost mut pkt: spec::Packet = arbitrary();
        proof { pkt = crate::ports::kad::surface::transport::axiom_inbound_put(source, self.gid(), record, request_id); }
        proof { // [IOMatch-in] the event enters the record; the packet it delivered is read in it
            crate::ports::kad::surface::inputs::lemma_reads_last(self.gid(), self.grecvd@@, pkt);
            assert(crate::ports::kad::surface::inputs::recv_ok(self.gid(), self.grecvd@@, self.glog@@));
        }
        let ghost log0 = self.glog@@;
        let ghost w = match pkt.body { spec::Body::PutValue { record: w } => w, _ => arbitrary() };
        if record.publisher.as_ref() == Some(self.kbuckets.local_key().preimage()) {
            // If the (alleged) publisher is the local node, do nothing. The record of
            // the original publisher should never change as a result of replication
            // and the publisher is always assumed to have the "right" value.
            let ghost ev = HandlerIn::PutRecordRes { key: record.key, value: record.value, request_id }; // [outputs]
            // [port, K3, I] one segment: RecvPut, not stored, echoed. [SR] Recorded (and so certified) before the echo is
            // handed out.
            let ghost ps = seq![snode::reply(v0, pkt, spec::Body::PutValueResp { key: w.key, value: w.value }, self.gnow@)];
            let ghost step = snode::Step::RecvPut { stored: false, expires: None };
            proof {
                assert(ps.to_set() =~= set![ps[0]]);
                assert(gl::apply_sets(v0, Seq::<gl::Field>::empty()) == v0);
                gl::lemma_full_seg(self.gcfg@, self.gid(), log0, self.gnow@, Some(pkt), Seq::empty(), ps, step);
                gl::lemma_full_seg_recorded(log0, self.gnow@, Some(pkt), Seq::empty(), ps, step);
            }
            proof { let gl_to = gl::full_seg(log0, self.gnow@, Some(pkt), Seq::empty(), ps, step); let gl_c = self.gcfg@; let gl_id = self.gid(); glog_to(self.glog.borrow_mut(), gl_c, gl_id, gl_to); } // [A21]
            proof { crate::ports::kad::surface::transport::lemma_sent_ok_of_recorded(self.gid(), self.glog@@, ps[0], source, ev); }
            let ghost gp = ps[0]; // [A24, KIO] the echo's packet, for the send record
            let ghost gid0 = self.gid();   // [SR] read before the queue is borrowed
            hand_out(&mut self.queued_events, &self.glog, Tracked(self.gsent.borrow_mut()), ToSwarm::NotifyHandler {   // [port, SR] `self.queued_events.push_back`
                peer_id: source,
                handler: NotifyHandler::One(connection),
                event: HandlerIn::PutRecordRes {
                    key: record.key,
                    value: record.value,
                    request_id,
                },
            }, Ghost(gid0), Ghost(gp));
            proof { // [outputs] the echo queued is the segment's send
                lemma_queue_extend(old(self).queued_events@, self.queued_events@, self.gid(), log0, self.glog@@);
            }
            return;
        }

        let now = Instant::now();
        proof { crate::ports::kad::surface::transport::axiom_handled_after(pkt, now); } // [port, K3, I] KG3
        let ghost tnow = crate::ports::kad::surface::views::time_of(now);
        let ghost mut stored = false;
        let ghost mut g2 = self.grec_of(); // [ghost-mirrors] the provenance after the step

        // Calculate the expiration exponentially inversely proportional to the
        // number of nodes between the local node and the closest node to the key
        // (beyond the replication factor). This ensures avoiding over-caching
        // outside of the k closest nodes to a key.
        let target = kbucket::Key::new(record.key.clone());
        let num_between = self.kbuckets.count_nodes_between(&target);
        let k = self.queries.config().replication_factor.get();
        let num_beyond_k = (usize::max(k, num_between) - k) as u32;
        // [port, K2, T3] `self.record_ttl.map(|ttl| now + exp_decrease(ttl, num_beyond_k))` -> a `match`
        let expiration = match self.record_ttl {
            Some(ttl) => Some(now + exp_decrease(ttl, num_beyond_k)),
            None => None,
        };
        // The smaller TTL prevails. Only if neither TTL is set is the record
        // stored "forever".
        // [fix, KAD-06] `record.expires.or(expiration).min(expiration)`: `Option`'s order puts `None` first, so without a
        // local TTL the received deadline became `None`, "forever". `None` is "no deadline" here: the earlier one wins.
        record.expires = match (record.expires, expiration) {
            (Some(a), Some(b)) => Some(if a <= b { a } else { b }),
            (a, None) => a,
            (None, b) => b,
        };

        let ghost bj = *self; // [port, K3-7, I]
        if let Some(job) = self.put_record_job.as_mut() {
            // Ignore the record in the next run of the replication
            // job, since we can assume the sender replicated the
            // record to the k closest peers. Effectively, only
            // one of the k closest peers performs a replication
            // in the configured interval, assuming a shared interval.
            job.skip(record.key.clone())
        }
        proof { // [port, K3-7] only the record job's skip list changed
            assert(self.jobs_ok() == bj.jobs_ok());
            assert(self.node_view() == bj.node_view());
        }

        // While records received from a publisher, as well as records that do
        // not exist locally should always (attempted to) be stored, there is a
        // choice here w.r.t. the handling of replicated records whose keys refer
        // to records that exist locally: The value and / or the publisher may
        // either be overridden or left unchanged. At the moment and in the
        // absence of a decisive argument for another option, both are always
        // overridden as it avoids having to load the existing record in the
        // first place.

        if !record.is_expired(now) {
            // The record is cloned because of the weird libp2p protocol
            // requirement to send back the value in the response, although this
            // is a waste of resources.
            match self.record_filtering {
                StoreInserts::Unfiltered => match self.store.put(record.clone()) {
                    Ok(()) => {
                        proof { stored = true; } // [port, K3, I]
                        proof { g2 = g2.insert(w.key, (w.origin, w.hops + 1)); } // [ghost-mirrors]
                        crate::ports::kad::shims::tracing::debug!(
                            record=?record.key,
                            "Record stored: {} bytes",
                            record.value.len()
                        );
                        self.queued_events.push_back(ToSwarm::GenerateEvent(
                            Event::InboundRequest {
                                request: InboundRequest::PutRecord {
                                    source,
                                    connection,
                                    record: None,
                                },
                            },
                        ));
                    }
                    Err(e) => {
                        crate::ports::kad::shims::tracing::info!("Record not stored: {:?}", e);
                        self.queued_events.push_back(ToSwarm::NotifyHandler {
                            peer_id: source,
                            handler: NotifyHandler::One(connection),
                            event: HandlerIn::Reset(request_id),
                        });
                        // [port, K3, I] one segment: RecvPut, not stored, and no echo (the stream is reset)
                        let ghost ps = Seq::<spec::Packet>::empty();
                        let ghost step = snode::Step::RecvPut { stored: false, expires: None };
                        proof {
                            assert(ps.to_set() =~= Set::<spec::Packet>::empty());
                            assert(gl::apply_sets(v0, Seq::<gl::Field>::empty()) == v0);
                            assert(self.node_view() == v0);
                            gl::lemma_full_seg(self.gcfg@, self.gid(), log0, tnow, Some(pkt), Seq::empty(), ps, step);
                        }
                        proof { let gl_to = gl::full_seg(log0, tnow, Some(pkt), Seq::empty(), ps, step); let gl_c = self.gcfg@; let gl_id = self.gid(); glog_to(self.glog.borrow_mut(), gl_c, gl_id, gl_to); } // [A21]
                        self.gnow = Ghost(tnow);
                        return;
                    }
                },
                StoreInserts::FilterBoth => {
                    self.queued_events
                        .push_back(ToSwarm::GenerateEvent(Event::InboundRequest {
                            request: InboundRequest::PutRecord {
                                source,
                                connection,
                                record: Some(record.clone()),
                            },
                        }));
                }
            }
        }

        // The remote receives a [`HandlerIn::PutRecordRes`] even in the
        // case where the record is discarded due to being expired. Given that
        // the remote sent the local node a [`HandlerEvent::PutRecord`]
        // request, the remote perceives the local node as one node among the k
        // closest nodes to the target. In addition returning
        // [`HandlerIn::PutRecordRes`] does not reveal any internal
        // information to a possibly malicious remote node.
        // [port, K3, I] one segment: RecvPut, stored or not, echoed
        let ghost ps = seq![snode::reply(v0, pkt, spec::Body::PutValueResp { key: w.key, value: w.value }, tnow)];
        let ghost dl = crate::ports::kad::surface::views::deadline_view(record.expires);
        let ghost fs = if stored { seq![gl::Field::Store(store_view(self.store.records_view(), g2))] } else { Seq::<gl::Field>::empty() };
        let ghost step = snode::Step::RecvPut { stored, expires: if stored { dl } else { None } };
        proof {
            assert(ps.to_set() =~= set![ps[0]]);
            if stored {
                assert(fs.drop_last() =~= Seq::<gl::Field>::empty());
                assert(gl::apply_sets(v0, fs.drop_last()) == v0);
                assert(store_view(self.store.records_view(), g2) =~= v0.store.insert(w.key, spec::Record { expires: dl, ..spec::decode(w, tnow) }));
                assert(spec::live(dl, tnow));
                assert(spec::no_later(dl, spec::decode(w, tnow).expires)); // with KG13
            } else {
                assert(store_view(self.store.records_view(), g2) =~= v0.store);
            }
            gl::lemma_full_seg(self.gcfg@, self.gid(), log0, tnow, Some(pkt), fs, ps, step);
        }
        proof { let gl_to = gl::full_seg(log0, tnow, Some(pkt), fs, ps, step); let gl_c = self.gcfg@; let gl_id = self.gid(); glog_to(self.glog.borrow_mut(), gl_c, gl_id, gl_to); } // [A21]
        proof { // [ghost-mirrors] the view follows the logged store
            lemma_grec_of(*self, g2);
            assert(self.node_view().store =~= store_view(self.store.records_view(), g2));
            assert(self.node_view().providers =~= v0.providers);
            assert(self.node_view().provided =~= v0.provided);
            assert(self.node_view() == gl::apply_sets(v0, fs));
        }
        self.gnow = Ghost(tnow);
        let ghost ev = HandlerIn::PutRecordRes { key: record.key, value: record.value, request_id }; // [outputs]
        proof { // [SR] the echo is recorded (its segment certified) before it is handed out
            gl::lemma_full_seg_recorded(log0, tnow, Some(pkt), fs, ps, step);
            crate::ports::kad::surface::transport::lemma_sent_ok_of_recorded(self.gid(), self.glog@@, ps[0], source, ev);
        }
        let ghost gp = ps[0]; // [A24, KIO] the echo's packet, for the send record
        let ghost gid0 = self.gid();   // [SR] read before the queue is borrowed
        hand_out(&mut self.queued_events, &self.glog, Tracked(self.gsent.borrow_mut()), ToSwarm::NotifyHandler {   // [port, SR] `self.queued_events.push_back`
            peer_id: source,
            handler: NotifyHandler::One(connection),
            event: HandlerIn::PutRecordRes {
                key: record.key,
                value: record.value,
                request_id,
            },
        }, Ghost(gid0), Ghost(gp));
        proof { // [outputs] the echo queued is the segment's send
            gl::lemma_full_seg_recorded(log0, tnow, Some(pkt), fs, ps, step);
            crate::ports::kad::surface::transport::lemma_sent_ok_of_recorded(self.gid(), self.glog@@, ps[0], source, ev);
            // [KCH] a stored record's report names the echo recorded
            assert forall|i: int| old(self).queued_events@.len() <= i < self.queued_events@.len()
                implies entry_ok(#[trigger] self.queued_events@[i], self.gid(), self.glog@@) by {
                if i < self.queued_events@.len() - 1 {
                    assert(put_report(self.queued_events@[i], source));
                    lemma_put_report_ok(self.queued_events@[i], self.gid(), self.glog@@, ps[0], source);
                }
            }
            lemma_queue_extend(old(self).queued_events@, self.queued_events@, self.gid(), log0, self.glog@@);
        }
    }

    /// Processes a provider record received from a peer.
    fn provider_received(&mut self, key: record::Key, provider: KadPeer,
        Ghost(tok): Ghost<crate::ports::kad::surface::inputs::Input>)
        requires old(self).inv(), // [port, K3] contract
            old(self).handed(tok), // [A24, KIO] the entry crossed the event: it is the receive record's last
            // [IOMatch-in] the event, from the peer the provider record names
            tok.1 == (HandlerEvent::AddProvider { key, provider }), peer_rank(tok.0) == peer_rank(provider.node_id),
        ensures self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            crate::ports::kad::surface::inputs::rx_new(self.gid(), tok, old(self).log_of(), self.log_of()), // [8.6] what it consumes, the event handed in reads as
            self.gsent == old(self).gsent, self.grecvd == old(self).grecvd, // [A24, KIO] no I/O: both records as they were
    {
        broadcast use crate::ports::kad::surface::inputs::group_rx; // [8.6]
        // [port, K3, I] the ADD_PROVIDER packet the handler delivered (KG2). Its source is taken to be the
        // provider it names: the caller's arm returns before calling here unless `provider.node_id == source`
        // (that arm is not yet in the verified region)
        let ghost v0 = self.node_view();
        let ghost mut pkt: spec::Packet = arbitrary();
        proof {
            pkt = crate::ports::kad::surface::transport::axiom_inbound_add_provider(provider.node_id, self.gid(), key,
                provider.node_id, provider.multiaddrs@);
        }
        proof { // [IOMatch-in] the event enters the record; the packet it delivered is read in it
            crate::ports::kad::surface::inputs::lemma_reads_last(self.gid(), self.grecvd@@, pkt);
            assert(crate::ports::kad::surface::inputs::recv_ok(self.gid(), self.grecvd@@, self.glog@@));
        }
        let ghost log0 = self.glog@@;
        let ghost kv = crate::ports::kad::surface::views::key_view(key);
        let ghost src = peer_rank(provider.node_id);
        let ghost addrs = crate::ports::kad::surface::views::addrs_view(provider.multiaddrs@);
        let ghost no_ps = Seq::<spec::Packet>::empty();
        proof { assert(no_ps.to_set() =~= Set::<spec::Packet>::empty()); }
        if &provider.node_id != self.kbuckets.local_key().preimage() {
            let record = ProviderRecord {
                key,
                provider: provider.node_id,
                // [port, K2, T3] `self.provider_record_ttl.map(|ttl| Instant::now() + ttl)` -> a `match`
                expires: match self.provider_record_ttl { Some(ttl) => Some(Instant::now() + ttl), None => None },
                addresses: provider.multiaddrs,
            };
            // [port, K3, I] the segment's clock reading: the one the deadline was computed from, if any
            let ghost tnow: nat = match (record.expires, self.provider_record_ttl) {
                (Some(e), Some(ttl)) => (crate::ports::kad::surface::views::time_of(e) - crate::ports::kad::shims::web_time::dur_ticks(ttl)) as nat,
                _ => self.gnow@,
            };
            let ghost dl = crate::ports::kad::surface::views::deadline_view(record.expires);
            let ghost pv0 = self.store.providers_view();
            let ghost rec = record;
            match self.record_filtering {
                StoreInserts::Unfiltered => {
                    if let Err(e) = self.store.add_provider(record) {
                        crate::ports::kad::shims::tracing::info!("Provider record not stored: {:?}", e);
                        // [port, K3, I] one segment: RecvAddProvider, not accepted (the store refused)
                        let ghost step = snode::Step::RecvAddProvider { accept: false, expires: None };
                        proof {
                            assert(self.node_view().store =~= v0.store);
                            assert(self.node_view().providers =~= v0.providers);
                            assert(self.node_view().provided =~= v0.provided);
                            assert(gl::apply_sets(v0, Seq::<gl::Field>::empty()) == v0);
                            gl::lemma_full_seg(self.gcfg@, self.gid(), log0, tnow, Some(pkt), Seq::empty(), no_ps, step);
                        }
                        proof { let gl_to = gl::full_seg(log0, tnow, Some(pkt), Seq::empty(), no_ps, step); let gl_c = self.gcfg@; let gl_id = self.gid(); glog_to(self.glog.borrow_mut(), gl_c, gl_id, gl_to); } // [A21]
                        return;
                    }

                    self.queued_events
                        .push_back(ToSwarm::GenerateEvent(Event::InboundRequest {
                            request: InboundRequest::AddProvider { record: None },
                        }));
                }
                StoreInserts::FilterBoth => {
                    self.queued_events
                        .push_back(ToSwarm::GenerateEvent(Event::InboundRequest {
                            request: InboundRequest::AddProvider {
                                record: Some(record),
                            },
                        }));
                }
            }
            // [port, K3, I] one segment: RecvAddProvider, accepted exactly when the store kept the entry
            let ghost accept = self.store.providers_view() != pv0;
            let ghost fs = if accept { seq![gl::Field::Providers(self.node_view().providers)] } else { Seq::<gl::Field>::empty() };
            let ghost step = snode::Step::RecvAddProvider { accept, expires: dl };
            proof {
                assert(self.node_view().store =~= v0.store);
                if accept {
                    assert(fs.drop_last() =~= Seq::<gl::Field>::empty());
                    assert(gl::apply_sets(v0, fs.drop_last()) == v0);
                    assert(self.store.providers_view() == pv0.insert((kv, src), rec));
                    assert(src != self.gid());
                    lemma_own_insert(pv0, self.gid(), kv, src, rec);
                    assert(self.node_view().providers =~= v0.providers.insert((kv, src),
                        spec::ProviderEntry { expires: dl, addrs }));
                    assert(src != self.gid());
                    assert(self.node_view().provided =~= v0.provided) by {
                        let id = self.gid();
                        let pv1 = self.store.providers_view();
                        assert forall|k: spec::Key| #[trigger] self.node_view().provided.contains_key(k) <==> v0.provided.contains_key(k) by {
                            if pv1.contains_key((k, id)) { assert(pv1.dom().filter(|kp: (spec::Key, spec::PeerId)| kp.1 == id).contains((k, id))); }
                            if pv0.contains_key((k, id)) { assert(pv0.dom().filter(|kp: (spec::Key, spec::PeerId)| kp.1 == id).contains((k, id)));
                                assert(pv1.dom().filter(|kp: (spec::Key, spec::PeerId)| kp.1 == id).contains((k, id))); }
                        }
                    }
                    assert(self.node_view() == gl::apply_sets(v0, fs));
                } else {
                    assert(self.node_view().providers =~= v0.providers);
                    assert(self.node_view().provided =~= v0.provided);
                    assert(gl::apply_sets(v0, fs) == v0);
                }
                gl::lemma_full_seg(self.gcfg@, self.gid(), log0, tnow, Some(pkt), fs, no_ps, step);
            }
            proof { let gl_to = gl::full_seg(log0, tnow, Some(pkt), fs, no_ps, step); let gl_c = self.gcfg@; let gl_id = self.gid(); glog_to(self.glog.borrow_mut(), gl_c, gl_id, gl_to); } // [A21]
            proof { // [KCH] the announcement's report names the segment that received it
                assert(self.glog@@[self.glog@@.len() - 1] == gl::Entry::Close(gl::KadLabel { step, now: tnow, recv: Some(pkt) }));
                assert forall|i: int| old(self).queued_events@.len() <= i < self.queued_events@.len()
                    implies entry_ok(#[trigger] self.queued_events@[i], self.gid(), self.glog@@) by {
                    assert(add_report(self.queued_events@[i]));
                    lemma_add_report_ok(self.queued_events@[i], self.gid(), self.glog@@);
                }
                lemma_queue_extend(old(self).queued_events@, self.queued_events@, self.gid(), log0, self.glog@@);
            }
        } else {
            // [port, K3, I] one segment: RecvAddProvider, not accepted (the record names this node)
            let ghost step = snode::Step::RecvAddProvider { accept: false, expires: None };
            proof {
                assert(gl::apply_sets(v0, Seq::<gl::Field>::empty()) == v0);
                gl::lemma_full_seg(self.gcfg@, self.gid(), log0, self.gnow@, Some(pkt), Seq::empty(), no_ps, step);
            }
            proof { let gl_to = gl::full_seg(log0, self.gnow@, Some(pkt), Seq::empty(), no_ps, step); let gl_c = self.gcfg@; let gl_id = self.gid(); glog_to(self.glog.borrow_mut(), gl_c, gl_id, gl_to); } // [A21]
        }
    }

    /// [port, K3-5, I] Logs a request served without a change to the node (`ServeFindNode`, `ServeGet`): one segment at
    /// reading `t` that consumes `pkt` and sends the reply with `body`. Ghost state only.
    fn log_serve(&mut self, Ghost(tok): Ghost<crate::ports::kad::surface::inputs::Input>,
        Ghost(pkt): Ghost<spec::Packet>, Ghost(body): Ghost<spec::Body>, Ghost(t): Ghost<nat>, Ghost(step): Ghost<snode::Step>)
        requires
            old(self).handed(tok), // [A24, KIO] the entry crossed the event: it is the receive record's last
            old(self).inv(),
            snode::node_step(old(self).gcfg@, t, old(self).node_view(), old(self).node_view(), Some(pkt),
                set![snode::reply(old(self).node_view(), pkt, body, t)], step),
            crate::ports::kad::surface::inputs::reads(old(self).gid(), tok, pkt), // [IOMatch-in] the request is the event's
        ensures
            self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            crate::ports::kad::surface::inputs::rx_new(self.gid(), tok, old(self).log_of(), self.log_of()), // [8.6] what it consumes, the event handed in reads as
            *self == (Behaviour { glog: self.glog, ..*old(self) }),
            gl::recorded(self.glog@@, snode::reply(old(self).node_view(), pkt, body, t)), // [outputs] the reply is recorded
    {
        broadcast use crate::ports::kad::surface::inputs::group_rx; // [8.6]
        let ghost v0 = self.node_view();
        let ghost ps = seq![snode::reply(v0, pkt, body, t)];
        proof { // [IOMatch-in] the event enters the record; the request it delivered is read in it
            crate::ports::kad::surface::inputs::lemma_reads_last(self.gid(), self.grecvd@@, pkt);
            assert(crate::ports::kad::surface::inputs::recv_ok(self.gid(), self.grecvd@@, self.glog@@));
        }
        proof {
            assert(ps.to_set() =~= set![ps[0]]);
            assert(gl::apply_sets(v0, Seq::<gl::Field>::empty()) == v0);
            gl::lemma_full_seg(self.gcfg@, self.gid(), self.glog@@, t, Some(pkt), Seq::empty(), ps, step);
            gl::lemma_full_seg_recorded(self.glog@@, t, Some(pkt), Seq::empty(), ps, step);
        }
        proof { let gl_to = gl::full_seg(self.glog@@, t, Some(pkt), Seq::empty(), ps, step); let gl_c = self.gcfg@; let gl_id = self.gid(); glog_to(self.glog.borrow_mut(), gl_c, gl_id, gl_to); } // [A21]
    }

    /// [port, K3-5] The reply `find_closest_local_peers` gives depends on the table and the node only.
    proof fn lemma_closest_of_frame(&self, o: &Self, kb: kbucket::KeyBytes, src: spec::PeerId, n: nat)
        requires self.kbuckets == o.kbuckets, self.local_peer_id == o.local_peer_id,
        ensures self.closest_of(kb, src, n) == o.closest_of(kb, src, n),
    {
    }

    /// [port, K3-5, I] Logs a request's failure about query `qid` to `src` (a `QueryError`; [K3-4b] a dial failure, the
    /// last connection closed), since the state `b0`, after the pool informed the query (if it holds it): when the
    /// lookup failed the candidate, `RequestFailed` for its request to `src`, which is pending (`waits_ok`; the only one,
    /// no lookup contacting a peer twice); otherwise nothing. Ghost state only; restores the invariant.
    fn log_request_failed(&mut self, Ghost(b0): Ghost<Self>, Ghost(qid): Ghost<QueryId>, Ghost(src): Ghost<PeerId>)
        requires
            b0.inv(),
            *old(self) == (Behaviour { queries: old(self).queries, ..b0 }),
            Self::informed(b0.queries, old(self).queries, qid, src),
        ensures
            self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            crate::ports::kad::surface::inputs::quiet(old(self).log_of(), self.log_of()), // [8.6] no packet consumed
            *self == (Behaviour { glog: self.glog, ..*old(self) }),
            self.gissued() == old(self).gissued(),
            self.gnext_seq() == old(self).gnext_seq(),
            self.goutputs() == old(self).goutputs(),
            self.gmanual() == old(self).gmanual(),
            self.grec_of() == old(self).grec_of(), // [ghost-mirrors] no `Store` field in the segment
            self.gtouched() == old(self).gtouched(),
    {
        proof { lemma_boot_ok(b0.queries, b0.bootstrap_status, old(self).queries, old(self).bootstrap_status); } // [port, K7-1]
        let ghost r = Self::lemma_request_failed(b0, self.queries, qid, src);
        proof { let gl_to = r.0; let gl_c = self.gcfg@; let gl_id = self.gid(); glog_to(self.glog.borrow_mut(), gl_c, gl_id, gl_to); } // [A21]
        proof { lemma_gqueries_norm(*self, b0.gqueries_of()); } // [ghost-mirrors] the replay's queries: the new pool's reading
        proof {
            lemma_puts_frame(b0.queries, self.queries, b0.gpending(), r.1, b0.gissued()); // [port, K3-5]
            lemma_announce_frame(b0.queries, self.queries, self.local_peer_id);
            assert(self.node_view() == (snode::Node { pending: r.1, queries: queries_view(self.queries, self.gqueries_of()), ..b0.node_view() }));
        }
    }

    /// [port, K3-5] The pool `p1` after query `qid`, if `p0` holds it, was told that the request to `src` failed
    /// (`on_failure`): the query keeps what `keeps` says and whether it has finished; its candidate `src`, if it was
    /// waited for, has failed.
    #[verifier::prophetic] // [port, K3-5] the query's invariant reads its iterator's backlog
    pub closed spec fn informed(p0: QueryPool, p1: QueryPool, qid: QueryId, src: PeerId) -> bool {
        &&& p1.spec_config() == p0.spec_config() && p1.spec_next_id() == p0.spec_next_id()
        &&& !p0.pool().contains_key(qid) ==> p1.pool() == p0.pool()
        &&& p0.pool().contains_key(qid) ==> ({
                let q0 = p0.pool()[qid];
                let q1 = p1.pool()[qid];
                &&& p1.pool() == p0.pool().insert(qid, q1)
                &&& q1.wf() && q1.keeps(&q0) && q1.spec_finished() == q0.spec_finished() && q1.emitted() == q0.emitted()
                &&& q1.cands() != q0.cands() ==> !q0.spec_finished() || q0.is_disjoint() // [port, K3-4b] ([fix, KAD-10] a disjoint lookup records)
                &&& q1.cands() == q0.cands()
                    || (q0.cands().contains_key(peer_rank(src))
                        && (q0.cands()[peer_rank(src)] == spec::Cand::Waiting || q0.cands()[peer_rank(src)] == spec::Cand::Unresponsive)
                        && q1.cands() == q0.cands().insert(peer_rank(src), spec::Cand::Failed))
                &&& paths_failed(q0, q1, peer_rank(src)) // [port, K7-2]
            })
    }

    /// [port, K3-5] The pool `p1` after query `qid`, if `p0` holds it, learnt from a reply of `src` that reported the peers
    /// `cs` (`discovered`): the query keeps what `keeps` says and whether it has finished; a lookup that has not finished
    /// learns when it waited for `src`; otherwise the candidates stay.
    #[verifier::prophetic] // [port, K3-5] the query's invariant reads its iterator's backlog
    pub closed spec fn learnt(p0: QueryPool, p1: QueryPool, qid: QueryId, src: PeerId, cs: Set<spec::PeerId>) -> bool {
        &&& p1.spec_config() == p0.spec_config() && p1.spec_next_id() == p0.spec_next_id()
        &&& !p0.pool().contains_key(qid) ==> p1.pool() == p0.pool()
        &&& p0.pool().contains_key(qid) ==> ({
                let q0 = p0.pool()[qid];
                let q1 = p1.pool()[qid];
                let aw = crate::ports::kad::query::takes(q0, peer_rank(src));
                &&& p1.pool() == p0.pool().insert(qid, q1)
                &&& q1.wf() && q1.keeps(&q0) && q1.spec_finished() == q0.spec_finished() && q1.emitted() == q0.emitted()
                &&& aw ==> q1.cands() == learn_set(q0.cands(), peer_rank(src), cs)
                &&& !aw ==> q1.cands() == q0.cands()
                &&& paths_learnt(q0, q1, peer_rank(src), cs, aw) // [port, K7-2]
            })
    }

    /// [port, K3-5] What `log_request_failed` logs: the log and the pending requests it leaves.
    #[verifier::spinoff_prover] // [port, K3-5] a separate solver
    proof fn lemma_request_failed(b0: Self, p1: QueryPool, qid: QueryId, src: PeerId) -> (r: (Seq<gl::Entry>, Map<nat, spec::Request>))
        requires b0.inv(), Self::informed(b0.queries, p1, qid, src),
        ensures
            query_inv(p1, b0.gqueries_of(), b0.gcfg@),
            gl::log_inv(b0.gcfg@, b0.gid(), r.0), gl::fully_closed(r.0), gl::log_grows(b0.glog@@, r.0),
            crate::ports::kad::surface::inputs::quiet(b0.glog@@, r.0), // [IOMatch-in]
            gl::replay(b0.gid(), r.0) == (snode::Node { pending: r.1, queries: queries_view(p1, b0.gqueries_of()), ..b0.node_view() }),
            forall|seq: nat| #[trigger] r.1.contains_key(seq) ==> b0.node_view().pending.contains_key(seq)
                && r.1[seq] == b0.node_view().pending[seq], // [port, K3-5]
            waits_ok(p1, r.1), // [port, K3-4b]
    {
        broadcast use crate::ports::kad::surface::inputs::group_quiet; // [IOMatch-in] what follows logs no packet consumed
        let c = b0.gcfg@;
        let id = b0.gid();
        let p0 = b0.queries;
        let meta = b0.gqueries_of();
        let v0 = b0.node_view();
        if p0.pool().contains_key(qid) {
            let m = qid.idx();
            let q0 = p0.pool()[qid];
            let q1 = p1.pool()[qid];
            lemma_pool_pq_ok(p0, meta, c, qid);
            lemma_failed_frame(q0, q1, peer_rank(src)); // [port, K7-2]
            lemma_paths_ready_frame(q0, q1);
            lemma_pool_updated(p0, p1, qid, meta, c);
            assert(shrinks(q0, q1)); // [port, K3-4b] the query fails a candidate at most
            assert forall|q: QueryId| #[trigger] p1.pool().contains_key(q) && q != qid implies p0.pool().contains_key(q)
                && shrinks(p0.pool()[q], p1.pool()[q]) by {
                assert(p1.pool()[q] == p0.pool()[q]);
            }
            if q1.cands() == q0.cands() {
                lemma_waits(p0, p1, v0.pending, v0.pending); // [port, K3-4b]
                lemma_failed_same(q0, q1, peer_rank(src)); // [port, K7-2] the paths stay
                lemma_view_frame(q0, q1, meta[m]);
                assert(query_view(q1, meta[m]) == query_view(q0, meta[m]));
                reveal(query_inv);
                assert(queries_view(p1, meta) =~= queries_view(p0, meta));
                (b0.glog@@, v0.pending)
            } else {
                // one segment: `RequestFailed` for the lookup's request to `src`
                let mq = meta[m];
                let rk = peer_rank(src);
                crate::protocol::Kademlia::node_inv::lemma_log_node_ok(c, id, b0.glog@@);
                q0.lemma_cands_lookup();
                reveal(query_inv);
                // [port, K3-4b] the lookup's pending request to `src` (`waits_ok`)
                reveal(waits_ok);
                assert(q0.looks_up() && !q0.spec_finished());
                assert(waits_q(q0, m, v0.pending));
                assert(q0.cands().contains_key(rk) && crate::protocol::Kademlia::lookup::awaiting(q0.cands()[rk]));
                let seq = choose|seq: nat| #[trigger] v0.pending.contains_key(seq) && v0.pending[seq].query == m
                    && v0.pending[seq].peer == rk && crate::protocol::Kademlia::lookup_defs::lookup_kind(v0.pending[seq].kind);
                let v1 = snode::Node {
                    pending: v0.pending.remove(seq),
                    queries: v0.queries.insert(m, crate::protocol::Kademlia::lookup_defs::failed(v0.queries[m], rk)),
                    ..v0 };
                let fs = seq![gl::Field::Pending(v1.pending), gl::Field::Queries(v1.queries)];
                let step = snode::Step::RequestFailed { seq };
                // the query looks up and is active (`pq_ok`); the request is pending (`waits_ok`)
                assert(q0.looks_up());
                assert(v0.queries[m] == query_view(q0, mq));
                assert(mq.active); // [port, K7-1] at any step: the pending request is of the current one
                assert(v0.queries.contains_key(m));
                assert(v0.pending.contains_key(seq));
                assert(crate::protocol::Kademlia::lookup_defs::lookup_kind(v0.pending[seq].kind));
                assert(v0.queries[m].cands =~= q0.cands());
                assert(v1.queries[m] == query_view(q1, mq)) by {
                    assert(query_view(q1, mq).cands =~= q0.cands().insert(rk, spec::Cand::Failed));
                    if q0.is_disjoint() { // [port, K7-2] every path waiting for `src` fails it (`outcome_paths`)
                        assert(query_view(q1, mq).paths =~= v1.queries[m].paths) by {
                            assert forall|i: int| 0 <= i < v1.queries[m].paths.len() implies #[trigger] query_view(q1, mq).paths[i]
                                == v1.queries[m].paths[i] by {
                                assert(v0.queries[m].paths[i] == (spec::Path { cands: q0.path_cands(i), referrer: mq.paths[i].referrer,
                                    done: q0.path_done(i) }));
                            }
                        }
                    }
                }
                assert(gl::apply_sets(v0, fs) == v1) by {
                    assert(fs.drop_last().drop_last() =~= Seq::<gl::Field>::empty());
                    assert(gl::apply_sets(v0, fs.drop_last().drop_last()) == v0);
                    assert(gl::apply_sets(v0, fs.drop_last()) == (snode::Node { pending: v1.pending, ..v0 }));
                }
                gl::lemma_local_seg(c, id, b0.glog@@, b0.gnow@, fs, step);
                assert(queries_view(p1, meta) =~= v1.queries);
                // [port, K3-4b] the request removed is to `src`, which query `m` no longer waits for
                assert forall|s2: nat| #[trigger] v0.pending.contains_key(s2) implies (v1.pending.contains_key(s2)
                    && v1.pending[s2] == v0.pending[s2]) || !waited(p1, v0.pending[s2].query, v0.pending[s2].peer) by {
                    if s2 == seq {
                        assert forall|q: QueryId| #[trigger] p1.pool().contains_key(q) && q.idx() == m implies q == qid by {
                            QueryId::lemma_idx_injective(q, qid);
                        }
                    }
                }
                lemma_waits(p0, p1, v0.pending, v1.pending);
                (gl::local_seg(b0.glog@@, b0.gnow@, fs, step), v1.pending)
            }
        } else {
            lemma_pool_same(p0, p1, meta, c);
            assert(p1.pool() == p0.pool()); // [port, K3-4b]
            assert forall|q: QueryId| #[trigger] p1.pool().contains_key(q) implies p0.pool().contains_key(q)
                && shrinks(p0.pool()[q], p1.pool()[q]) by {}
            lemma_waits(p0, p1, v0.pending, v0.pending);
            (b0.glog@@, v0.pending)
        }
    }

    /// [port, K3-5] The pool `p1` after a response from `src` about query `qid` (if `p0` holds it): the query keeps its
    /// iterator's views and, unless it looks up, its info; a lookup's info changes at most in its progress (`info_ok`);
    /// a lookup that has not finished learns from the reported peers `cs` when it waited for `src`, and otherwise the
    /// candidates stay.
    #[verifier::prophetic] // [port, K3-5] the query's invariant reads its iterator's backlog
    pub closed spec fn responded(p0: QueryPool, p1: QueryPool, qid: QueryId, src: PeerId, cs: Set<spec::PeerId>) -> bool {
        &&& p1.spec_config() == p0.spec_config() && p1.spec_next_id() == p0.spec_next_id()
        &&& !p0.pool().contains_key(qid) ==> p1.pool() == p0.pool()
        &&& p0.pool().contains_key(qid) ==> ({
                let q0 = p0.pool()[qid];
                let q1 = p1.pool()[qid];
                let aw = crate::ports::kad::query::takes(q0, peer_rank(src));
                &&& p1.pool() == p0.pool().insert(qid, q1)
                &&& q1.wf() && q1.spec_id() == q0.spec_id() && q1.looks_up() == q0.looks_up() && q1.members() == q0.members()
                &&& q1.spec_phase() == q0.spec_phase() // [fix, KAD-02]
                &&& q1.spec_target() == q0.spec_target() && q1.spec_num_results() == q0.spec_num_results()
                &&& q1.spec_finished() == q0.spec_finished() && q1.emitted() == q0.emitted()
                &&& q1.is_disjoint() == q0.is_disjoint() // [port, K7-2]
                &&& aw ==> q1.cands() == learn_set(q0.cands(), peer_rank(src), cs)
                &&& !aw ==> q1.cands() == q0.cands()
                &&& paths_learnt(q0, q1, peer_rank(src), cs, aw) // [port, K7-2]
                &&& !q0.looks_up() ==> q1.spec_info() == q0.spec_info()
                &&& q0.looks_up() ==> info_ok(q0.spec_info(), q1.spec_info())
            })
    }

    /// [port, K3-5] What a response event logs, since the state `b0`, with the pool `p1` the code left: when the query
    /// looks up (the pool holds it), `RecvResponse` for the response packet (KG2) at the handler's reading; otherwise
    /// nothing. The log, the pending requests, the ghost records and the outputs it leaves. `body` is the event's
    /// content (a GET_VALUE reply's record given by `record`), `cs` the peers the code learnt from.
    #[verifier::spinoff_prover] // [port, K3-5] a separate solver
    proof fn lemma_response(b0: Self, p1: QueryPool, qid: QueryId, src: PeerId, body: spec::Body, record: Option<Record>,
        cs: Set<spec::PeerId>, rs: Seq<spec::PeerId>, ph: usize, h: Seq<crate::ports::kad::surface::inputs::Input>, tok: crate::ports::kad::surface::inputs::Input) -> (r: (Seq<gl::Entry>, Map<nat, spec::Request>, Map<spec::QueryId, spec::Query>, Seq<spec::Output>))
        requires
            b0.queries.pool().contains_key(qid) ==> b0.queries.pool()[qid].spec_phase() == ph, // [fix, KAD-02] the dispatcher's check
            b0.queries.pool().contains_key(qid) ==> body_matches(b0.queries.pool()[qid].spec_info(), body, record), // [fix, KAD-01]
            b0.inv(), Self::responded(b0.queries, p1, qid, src, cs), cs == rs.to_set().remove(b0.gid()),
            crate::ports::kad::surface::transport::response_premise(b0.node_view(), src, qid.idx(), ph as nat, body, record), // [A17b, KG2] the host's premise
            // the peers the code learnt from: a reply's closer peers ([fix, KAD-16] a GET_PROVIDERS reply's too, not its
            // providers)
            match body {
                spec::Body::FindNodeResp { closer } => rs == closer,
                spec::Body::GetValueResp { closer, .. } => rs == closer,
                spec::Body::GetProvidersResp { closer, .. } => rs == closer,
                _ => rs.len() == 0,
            },
            // [IOMatch-in] the input record `h` reads as every packet the response could be
            crate::ports::kad::surface::inputs::recv_ok(b0.gid(), h, b0.glog@@),
            forall|p: spec::Packet| #[trigger] crate::ports::kad::surface::transport::response_pkt(b0.node_view(), src, qid.idx(), ph as nat, body, record, p)
                ==> crate::ports::kad::surface::inputs::reads_in(b0.gid(), h, p),
            // [8.6] and the event `tok` handed in at this call reads as each
            forall|p: spec::Packet| #[trigger] crate::ports::kad::surface::transport::response_pkt(b0.node_view(), src, qid.idx(), ph as nat, body, record, p)
                ==> crate::ports::kad::surface::inputs::reads(b0.gid(), tok, p),
        ensures
            crate::ports::kad::surface::inputs::recv_ok(b0.gid(), h, r.0), // [IOMatch-in]
            crate::ports::kad::surface::inputs::rx_new(b0.gid(), tok, b0.glog@@, r.0), // [8.6] what the log gained consumes only what `tok` reads as
            query_inv(p1, r.2, b0.gcfg@),
            gl::log_inv(b0.gcfg@, b0.gid(), r.0), gl::fully_closed(r.0), gl::log_grows(b0.glog@@, r.0),
            gl::replay(b0.gid(), r.0) == (snode::Node { pending: r.1, queries: queries_view(p1, r.2), outputs: r.3, ..b0.node_view() }),
            forall|seq: nat| #[trigger] r.1.contains_key(seq) ==> b0.node_view().pending.contains_key(seq)
                && r.1[seq] == b0.node_view().pending[seq], // [port, K3-5]
            waits_ok(p1, r.1), // [port, K3-4b]
            // [port, K3-4b] the application events the arm pushes, one spec output each (coupling.md §2: an output next to
            // each `GenerateEvent`)
            r.3.len() == b0.node_view().outputs.len() + (if reports_output(b0.queries, qid, peer_rank(src), body, record) { 1int } else { 0int }),
            r.3.subrange(0, b0.node_view().outputs.len() as int) == b0.node_view().outputs,
            // [outputs, K3-10] the output pushed is the segment's third write, and says what the arm's event says
            reports_output(b0.queries, qid, peer_rank(src), body, record) ==> crate::ports::kad::surface::outputs::output_recorded(r.0, b0.glog@@.len() as int + 3,
                |o: spec::Output| response_output(o, qid, body, record)),
    {
        broadcast use crate::ports::kad::surface::inputs::group_rx; // [8.6]
        let c = b0.gcfg@;
        let id = b0.gid();
        let p0 = b0.queries;
        let meta = b0.gqueries_of();
        let v0 = b0.node_view();
        let m = qid.idx();
        let rk = peer_rank(src);
        if p0.pool().contains_key(qid) && p0.pool()[qid].looks_up() && p0.pool()[qid].cands().contains_key(rk)
            && crate::protocol::Kademlia::lookup::awaiting(p0.pool()[qid].cands()[rk]) {
            let q0 = p0.pool()[qid];
            let q1 = p1.pool()[qid];
            let mq = meta[m];
            crate::protocol::Kademlia::node_inv::lemma_log_node_ok(c, id, b0.glog@@);
            reveal(query_inv);
            p0.lemma_wf_ids();
            p0.lemma_at(qid);
            assert(pq_ok(q0, mq) && !q0.spec_finished());
            assert(v0.queries[m] == query_view(q0, mq));
            // [port, K3-4b] the response answers a request the node issued to `src` for the lookup (KG2), a lookup
            // request (its kind matches a lookup reply, KG28); the lookup waits for `src`, so its request to `src` is
            // pending (`waits_ok`), and it is that one (no lookup contacts a peer twice within a step)
            let pkt = choose|pkt: spec::Packet| crate::ports::kad::surface::transport::response_pkt(v0, src, m, ph as nat, body, record, pkt); // [A17b]
            let seq = pkt.rpc.seq;
            assert(mq.active); // [port, K7-1] at any step (a bootstrap's later phases are later steps)
            // [port, K7-1] the request answered is of the query's current step ([fix, KAD-02] its token's phase is the
            // query's: the dispatcher drops the outcome of another phase's request; KG37 before); with the pending one
            // (of the current step, `step_ok`) to the same peer, it is that one (no recontact within a step)
            assert(v0.issued[seq].step == v0.queries[m].step);
            // [fix, KAD-01] the reply matches that request's kind: the dispatcher let it through (`body_matches`), and a
            // request of the current step has the step's kind (`step_ok`); KG28 assumed it
            lemma_reply_kind(q0, mq, body, record, pkt);
            assert(v0.issued[seq].kind == crate::protocol::Kademlia::node_inv::step_kind(v0.queries[m]));
            assert(spec::request_matches(v0.issued[seq].kind, pkt.body));
            assert(crate::protocol::Kademlia::lookup_defs::lookup_kind(v0.issued[seq].kind));
            reveal(waits_ok);
            assert(waits_q(q0, m, v0.pending));
            let s2 = choose|s2: nat| #[trigger] v0.pending.contains_key(s2) && v0.pending[s2].query == m
                && v0.pending[s2].peer == rk && crate::protocol::Kademlia::lookup_defs::lookup_kind(v0.pending[s2].kind);
            assert(v0.issued.contains_key(s2) && v0.issued[s2] == v0.pending[s2]);
            assert(s2 == seq);
            assert(v0.pending.contains_key(seq));
            let req = v0.pending[seq];
            assert(req == v0.issued[seq]);
            assert(crate::protocol::Kademlia::lookup_defs::is_lookup(mq));
            assert(crate::protocol::Kademlia::lookup_defs::lookup_kind(req.kind));
            assert(v0.queries[m].cands.contains_key(rk));
            assert(crate::protocol::Kademlia::lookup::awaiting(v0.queries[m].cands[rk]));
            assert(q1.cands() == learn_set(q0.cands(), rk, cs));
            // the response matches the request (`accepted_response`), and the peers learnt are the reply's
            let t = crate::ports::kad::surface::transport::decoded_at(pkt);
            let closer = match pkt.body {
                spec::Body::GetValueResp { closer, .. } => closer,
                spec::Body::GetProvidersResp { closer, .. } => closer,
                spec::Body::FindNodeResp { closer } => closer,
                _ => Seq::empty(),
            };
            // the response matches its request (KG28, KAD-01: failure-log #27, #28); the peers learnt are the reply's closer
            // peers ([fix, KAD-16] a GET_PROVIDERS reply's providers no longer among them)
            assert(spec::request_matches(req.kind, pkt.body));
            match pkt.body {
                spec::Body::PutValueResp { .. } => { assert(false); }, // a PUT_VALUE echo answers no lookup request
                _ => { assert(rs =~= closer); },
            }
            assert(snode::accepted_response(v0, pkt));
            let s2 = snode::answered(v0, pkt, t);
            let a = s2.queries[m];
            let lq = crate::protocol::Kademlia::lookup_defs::learn(v0.queries[m], rk, closer, id);
            assert(a.cands == lq.cands);
            assert(q1.cands() =~= a.cands);
            // [port, K7-2] the paths: a finished one as it was (the owner's has not finished); the spec's `learn_paths`
            lemma_learnt_frame(q0, q1, rk, cs, true);
            lemma_paths_ready_frame(q0, q1);
            if q0.is_disjoint() {
                let vq = v0.queries[m];
                let cs2 = closer.to_set().remove(id);
                assert(cs == cs2);
                assert(crate::protocol::Kademlia::lookup_defs::is_disjoint(vq) && vq.owner == q0.owner());
                assert(a.paths == crate::protocol::Kademlia::lookup_defs::learn_paths(vq, rk, closer, id) && a.owner == vq.owner);
                assert(query_view(q1, a).paths =~= a.paths) by {
                    assert forall|i: int| 0 <= i < a.paths.len() implies #[trigger] query_view(q1, a).paths[i] == a.paths[i] by {
                        assert(learnt_at(q0, q1, rk, cs, true, i));
                        assert(vq.paths[i] == (spec::Path { cands: q0.path_cands(i), referrer: mq.paths[i].referrer, done: q0.path_done(i) }));
                        if i == q0.owner()[rk] as int {
                            assert(q1.path_cands(i) =~= a.paths[i].cands);
                        }
                    }
                }
            }
            lemma_pq_ok_info(q0, q1, mq, a, c);
            assert(query_view(q1, a) == a);
            let meta1 = meta.insert(m, a);
            lemma_pool_set(p0, p1, qid, meta, a, c);
            assert(queries_view(p1, meta1) =~= s2.queries);
            let fs = seq![gl::Field::Pending(s2.pending), gl::Field::Queries(s2.queries), gl::Field::Outputs(s2.outputs)];
            assert(gl::apply_sets(v0, fs) == s2) by {
                assert(fs.drop_last().drop_last().drop_last() =~= Seq::<gl::Field>::empty());
                assert(gl::apply_sets(v0, fs.drop_last().drop_last().drop_last()) == v0);
                assert(fs.drop_last().drop_last() =~= seq![gl::Field::Pending(s2.pending)]);
                assert(gl::apply_sets(v0, fs.drop_last().drop_last()) == (snode::Node { pending: s2.pending, ..v0 }));
                assert(gl::apply_sets(v0, fs.drop_last()) == (snode::Node { pending: s2.pending, queries: s2.queries, ..v0 }));
            }
            let ps = Seq::<spec::Packet>::empty();
            assert(ps.to_set() =~= Set::<spec::Packet>::empty());
            gl::lemma_full_seg(c, id, b0.glog@@, t, Some(pkt), fs, ps, snode::Step::RecvResponse);
            // [port, K3-4b] the answered request is to `src`, which the lookup no longer waits for
            assert(shrinks(q0, q1));
            assert forall|q: QueryId| #[trigger] p1.pool().contains_key(q) && q != qid implies p0.pool().contains_key(q)
                && shrinks(p0.pool()[q], p1.pool()[q]) by {
                assert(p1.pool()[q] == p0.pool()[q]);
            }
            assert(s2.pending == v0.pending.remove(seq));
            assert forall|s3: nat| #[trigger] v0.pending.contains_key(s3) implies (s2.pending.contains_key(s3)
                && s2.pending[s3] == v0.pending[s3]) || !waited(p1, v0.pending[s3].query, v0.pending[s3].peer) by {
                if s3 == seq {
                    assert forall|q: QueryId| #[trigger] p1.pool().contains_key(q) && q.idx() == m implies q == qid by {
                        QueryId::lemma_idx_injective(q, qid);
                    }
                }
            }
            lemma_waits(p0, p1, v0.pending, s2.pending);
            // [port, K3-4b] the output the arm's event stands for
            assert(s2.outputs.len() == v0.outputs.len() + (if reports_output(p0, qid, rk, body, record) { 1int } else { 0int }));
            assert(s2.outputs.subrange(0, v0.outputs.len() as int) =~= v0.outputs);
            // [outputs, K3-10] the output pushed, at the segment's third write
            if reports_output(p0, qid, rk, body, record) {
                let l1 = gl::full_seg(b0.glog@@, t, Some(pkt), fs, ps, snode::Step::RecvResponse);
                crate::ports::kad::surface::outputs::lemma_full_seg_write(b0.glog@@, t, Some(pkt), fs, ps, snode::Step::RecvResponse, 2);
                assert(crate::ports::kad::surface::outputs::recorded(l1, b0.glog@@.len() as int + 3) == Some(s2.outputs.last()));
                assert(req.query == m);
                match pkt.body {
                    spec::Body::GetValueResp { record: Some(w), .. } => {
                        assert(s2.outputs.last() == (spec::Output::Found { query: m, from: rk, seq, record: spec::decode(w, t) }));
                        assert(record is Some);
                        assert(crate::ports::kad::surface::transport::delivers_reply_record(pkt, Some(w), record));
                        assert(crate::ports::kad::surface::outputs::record_agrees(spec::decode(w, t), record.unwrap()));
                    }
                    spec::Body::GetProvidersResp { providers, .. } => {
                        assert(s2.outputs.last() == (spec::Output::Providers { query: m, from: rk, seq, providers }));
                    }
                    _ => {}
                }
                assert(response_output(s2.outputs.last(), qid, body, record));
            }
            (gl::full_seg(b0.glog@@, t, Some(pkt), fs, ps, snode::Step::RecvResponse), s2.pending, meta1, s2.outputs)
        } else if p0.pool().contains_key(qid) && p0.pool()[qid].looks_up() {
            // [port, K3-4b] a lookup that no longer waits for `src` (it failed `src` at a connection's failure, and the
            // request was answered on another connection or sent later from `pending_rpcs`): the candidates stay, and
            // the spec has no step for the reply
            let q0 = p0.pool()[qid];
            let q1 = p1.pool()[qid];
            let mq = meta[m];
            reveal(query_inv);
            p0.lemma_wf_ids();
            p0.lemma_at(qid);
            assert(pq_ok(q0, mq) && !q0.spec_finished());
            assert(v0.queries[m] == query_view(q0, mq));
            lemma_learnt_frame(q0, q1, rk, cs, false); // [port, K7-2] the paths stay
            lemma_paths_ready_frame(q0, q1);
            lemma_pq_ok_info(q0, q1, mq, mq, c);
            lemma_pool_set(p0, p1, qid, meta, mq, c);
            assert(meta.insert(m, mq) =~= meta);
            lemma_view_frame(q0, q1, mq);
            assert(query_view(q1, mq) == query_view(q0, mq));
            assert(queries_view(p1, meta) =~= queries_view(p0, meta));
            assert forall|q: QueryId| #[trigger] p1.pool().contains_key(q) implies p0.pool().contains_key(q)
                && shrinks(p0.pool()[q], p1.pool()[q]) by {}
            lemma_waits(p0, p1, v0.pending, v0.pending);
            // [fix, KAD-18] the arms report nothing for a reply the query does not take (formerly KG30's axiom: the code
            // reported it)
            assert(v0.queries[m].cands =~= q0.cands());
            assert(!reports_output(p0, qid, rk, body, record));
            assert(v0.outputs.subrange(0, v0.outputs.len() as int) =~= v0.outputs);
            (b0.glog@@, v0.pending, meta, v0.outputs)
        } else if p0.pool().contains_key(qid) {
            // a query that does not look up: the code changes nothing the spec sees
            let q0 = p0.pool()[qid];
            let q1 = p1.pool()[qid];
            q0.lemma_cands_lookup();
            q1.lemma_cands_lookup();
            assert(q1.keeps(&q0));
            lemma_pool_updated(p0, p1, qid, meta, c);
            assert(query_view(q1, meta[m]) == query_view(q0, meta[m]));
            reveal(query_inv);
            assert(queries_view(p1, meta) =~= queries_view(p0, meta));
            assert forall|q: QueryId| #[trigger] p1.pool().contains_key(q) implies p0.pool().contains_key(q) // [port, K3-4b]
                && shrinks(p0.pool()[q], p1.pool()[q]) by {}
            lemma_waits(p0, p1, v0.pending, v0.pending);
            (b0.glog@@, v0.pending, meta, v0.outputs)
        } else {
            lemma_pool_same(p0, p1, meta, c);
            assert forall|q: QueryId| #[trigger] p1.pool().contains_key(q) implies p0.pool().contains_key(q) // [port, K3-4b]
                && shrinks(p0.pool()[q], p1.pool()[q]) by {}
            lemma_waits(p0, p1, v0.pending, v0.pending);
            (b0.glog@@, v0.pending, meta, v0.outputs)
        }
    }

    /// [port, K3-5] The pool `p1` after query `qid`'s info changed in a lookup's progress only (`info_ok`).
    #[verifier::prophetic] // [port, K3-5]
    pub closed spec fn info_changed(p0: QueryPool, p1: QueryPool, qid: QueryId) -> bool {
        &&& p1.spec_config() == p0.spec_config() && p1.spec_next_id() == p0.spec_next_id()
        &&& !p0.pool().contains_key(qid) ==> p1.pool() == p0.pool()
        &&& p0.pool().contains_key(qid) ==> ({
                let q0 = p0.pool()[qid];
                let q1 = p1.pool()[qid];
                &&& p1.pool() == p0.pool().insert(qid, q1)
                &&& q1.peers.peer_iter == q0.peers.peer_iter && q1.id == q0.id
                &&& q1.phase == q0.phase // [fix, KAD-02]
                &&& info_ok(q0.spec_info(), q1.spec_info())
            })
    }

    /// [port, K3-5] A progress change of the info keeps the pool well formed.
    proof fn lemma_info_changed_wf(p0: QueryPool, p1: QueryPool, qid: QueryId, meta: Map<spec::QueryId, spec::Query>,
        c: spec::Config)
        requires query_inv(p0, meta, c), Self::info_changed(p0, p1, qid),
        ensures p1.wf(),
    {
        reveal(query_inv);
        p0.lemma_wf_ids();
        if p0.pool().contains_key(qid) {
            p1.pool()[qid].lemma_iter_frame(&p0.pool()[qid]);
        }
        assert forall|q: QueryId| #[trigger] p1.pool().contains_key(q) implies p1.pool()[q].wf() && p1.pool()[q].spec_id() == q
            && q.idx() < p1.spec_next_id() by {
            assert(p0.pool().contains_key(q));
        }
        p1.lemma_wf_of();
    }

    /// [port, K3-5] A progress change of the info (`p0` to `pm`, none when `pm == p0`), then learning (`pm` to `p1`): a
    /// response's effect.
    proof fn lemma_learnt_responded(p0: QueryPool, pm: QueryPool, p1: QueryPool, qid: QueryId, src: PeerId,
        cs: Set<spec::PeerId>, meta: Map<spec::QueryId, spec::Query>, c: spec::Config)
        requires
            query_inv(p0, meta, c), pm == p0 || Self::info_changed(p0, pm, qid), Self::learnt(pm, p1, qid, src, cs),
        ensures Self::responded(p0, p1, qid, src, cs),
    {
        if p0.pool().contains_key(qid) {
            lemma_pool_pq_ok(p0, meta, c, qid);
            reveal(query_inv);
            p0.lemma_wf_ids();
            p0.lemma_at(qid);
            let q0 = p0.pool()[qid];
            let qm = pm.pool()[qid];
            let q1 = p1.pool()[qid];
            qm.lemma_iter_frame(&q0);
            let rk = peer_rank(src);
            let aw = crate::ports::kad::query::takes(qm, rk);
            lemma_learnt_transfer(qm, q0, q1, q1, rk, cs, aw); // [port, K7-2]
            assert(p1.pool() =~= p0.pool().insert(qid, q1));
            assert(info_ok(q0.spec_info(), q1.spec_info()) || !q0.looks_up());
        }
    }

    /// [port, K3-5] Learning (`p0` to `pm`), then a progress change of the info (`pm` to `p1`): a response's effect.
    proof fn lemma_info_responded(p0: QueryPool, pm: QueryPool, p1: QueryPool, qid: QueryId, src: PeerId,
        cs: Set<spec::PeerId>, meta: Map<spec::QueryId, spec::Query>, c: spec::Config)
        requires
            query_inv(p0, meta, c), Self::responded(p0, pm, qid, src, cs), Self::info_changed(pm, p1, qid),
        ensures Self::responded(p0, p1, qid, src, cs),
    {
        if p0.pool().contains_key(qid) {
            lemma_pool_pq_ok(p0, meta, c, qid);
            let q0 = p0.pool()[qid];
            let qm = pm.pool()[qid];
            let q1 = p1.pool()[qid];
            q1.lemma_iter_frame(&qm);
            let rk = peer_rank(src);
            let aw = crate::ports::kad::query::takes(q0, rk);
            lemma_learnt_transfer(q0, q0, qm, q1, rk, cs, aw); // [port, K7-2]
            assert(p1.pool() =~= p0.pool().insert(qid, q1));
        }
    }

    /// [port, K3-5] The pool `p1` after a PUT_VALUE echo from `src` about query `qid` (if `p0` holds it): the query is told
    /// of `src`'s success over no peers (a lookup that waited for `src` marks it answered), and a publication in its second
    /// phase lists `src` as acknowledging and finishes once the list reaches the quorum.
    #[verifier::prophetic] // [port, K3-5]
    pub closed spec fn put_responded(p0: QueryPool, p1: QueryPool, qid: QueryId, src: PeerId) -> bool {
        &&& p1.spec_config() == p0.spec_config() && p1.spec_next_id() == p0.spec_next_id()
        &&& !p0.pool().contains_key(qid) ==> p1.pool() == p0.pool()
        &&& p0.pool().contains_key(qid) ==> ({
                let q0 = p0.pool()[qid];
                let q1 = p1.pool()[qid];
                let aw = crate::ports::kad::query::takes(q0, peer_rank(src));
                &&& p1.pool() == p0.pool().insert(qid, q1)
                &&& q1.wf() && q1.spec_id() == q0.spec_id() && q1.looks_up() == q0.looks_up() && q1.members() == q0.members()
                &&& q1.spec_target() == q0.spec_target() && q1.spec_num_results() == q0.spec_num_results()
                &&& q1.emitted() == q0.emitted() && q1.is_disjoint() == q0.is_disjoint() // [port, K7-2]
                &&& q1.spec_phase() == q0.spec_phase() // [fix, KAD-02]
                &&& aw ==> q1.cands() == learn_set(q0.cands(), peer_rank(src), Set::empty())
                &&& !aw ==> q1.cands() == q0.cands()
                &&& paths_learnt(q0, q1, peer_rank(src), Set::empty(), aw) // [port, K7-2]
                &&& match q0.spec_info() {
                        QueryInfo::PutRecord { record, quorum, phase: PutRecordPhase::PutRecord { success, get_closest_peers_stats }, context } =>
                            (q1.spec_info() matches QueryInfo::PutRecord { record: r1, quorum: u1,
                                phase: PutRecordPhase::PutRecord { success: s1, get_closest_peers_stats: g1 }, context: c1 }
                                && r1 == record && u1 == quorum && c1 == context && g1 == get_closest_peers_stats
                                && s1@ == success@.push(src))
                            && (success@.len() + 1 >= quorum.get() ==> q1.spec_finished()),
                        _ => q1.spec_info() == q0.spec_info() && q1.spec_finished() == q0.spec_finished(),
                    }
            })
    }

    /// [port, K3-5] A publication's acknowledgement (`RecvResponse`, PUT_VALUE echo): the echo answers the pending
    /// PUT_VALUE request to `src` of the publication's step (KG2, KG28 and the request steps), the target acknowledges
    /// once (`puts_ok`), and the publication's view gains it.
    #[verifier::spinoff_prover] // [port, K3-5] a separate solver
    proof fn lemma_put_ack(b0: Self, p1: QueryPool, qid: QueryId, src: PeerId, body: spec::Body, ph: usize,
        h: Seq<crate::ports::kad::surface::inputs::Input>, tok: crate::ports::kad::surface::inputs::Input)
        -> (r: (Seq<gl::Entry>, Map<nat, spec::Request>, Map<spec::QueryId, spec::Query>))
        requires
            b0.queries.pool().contains_key(qid) ==> b0.queries.pool()[qid].spec_phase() == ph, // [fix, KAD-02]
            b0.queries.pool().contains_key(qid) ==> body_matches(b0.queries.pool()[qid].spec_info(), body, None), // [fix, KAD-01]
            b0.inv(), Self::put_responded(b0.queries, p1, qid, src), body is PutValueResp,
            crate::ports::kad::surface::transport::response_premise(b0.node_view(), src, qid.idx(), ph as nat, body, None), // [A17b, KG2] the host's premise
            b0.queries.pool().contains_key(qid),
            b0.queries.pool()[qid].spec_info() matches QueryInfo::PutRecord { phase: PutRecordPhase::PutRecord { .. }, .. },
            // [IOMatch-in] the input record `h` reads as every packet the response could be
            crate::ports::kad::surface::inputs::recv_ok(b0.gid(), h, b0.glog@@),
            forall|p: spec::Packet| #[trigger] crate::ports::kad::surface::transport::response_pkt(b0.node_view(), src, qid.idx(), ph as nat, body, None, p)
                ==> crate::ports::kad::surface::inputs::reads_in(b0.gid(), h, p),
            // [8.6] and the event `tok` handed in at this call reads as each
            forall|p: spec::Packet| #[trigger] crate::ports::kad::surface::transport::response_pkt(b0.node_view(), src, qid.idx(), ph as nat, body, None, p)
                ==> crate::ports::kad::surface::inputs::reads(b0.gid(), tok, p),
        ensures
            crate::ports::kad::surface::inputs::recv_ok(b0.gid(), h, r.0), // [IOMatch-in]
            crate::ports::kad::surface::inputs::rx_new(b0.gid(), tok, b0.glog@@, r.0), // [8.6] what the log gained consumes only what `tok` reads as
            query_inv(p1, r.2, b0.gcfg@), puts_ok(p1, r.1, b0.gissued()),
            gl::log_inv(b0.gcfg@, b0.gid(), r.0), gl::fully_closed(r.0), gl::log_grows(b0.glog@@, r.0),
            gl::replay(b0.gid(), r.0) == (snode::Node { pending: r.1, queries: queries_view(p1, r.2), ..b0.node_view() }),
            waits_ok(p1, r.1), // [port, K3-4b]
    {
        broadcast use crate::ports::kad::surface::inputs::group_rx; // [8.6]
        broadcast use crate::ports::kad::shims::libp2p_identity::axiom_peer_bytes_injective;
        let c = b0.gcfg@;
        let id = b0.gid();
        let p0 = b0.queries;
        let meta = b0.gqueries_of();
        let v0 = b0.node_view();
        let iss = b0.gissued();
        let m = qid.idx();
        let q0 = p0.pool()[qid];
        let q1 = p1.pool()[qid];
        let mq = meta[m];
        let rk = peer_rank(src);
        crate::protocol::Kademlia::node_inv::lemma_log_node_ok(c, id, b0.glog@@);
        reveal(query_inv);
        p0.lemma_wf_ids();
        p0.lemma_at(qid);
        assert(pq_ok(q0, mq));
        assert(v0.queries[m] == query_view(q0, mq));
        assert(!q0.looks_up());
        q0.lemma_cands_lookup();
        q1.lemma_cands_lookup();
        // the echo answers a PUT_VALUE request (KG28): one of the publication step's, so the pending one to `src`
        let pkt = choose|pkt: spec::Packet| crate::ports::kad::surface::transport::response_pkt(v0, src, m, ph as nat, body, None, pkt); // [A17b]
        let seq = pkt.rpc.seq;
        // the echo matches the request it answers ([fix, KAD-01] the dispatcher checked it, and a request of the current
        // step has the step's kind, `step_ok`; KG28 before)
        crate::protocol::Kademlia::node_inv::lemma_log_node_ok(b0.gcfg@, b0.gid(), b0.glog@@);
        lemma_reply_kind(q0, mq, body, None, pkt);
        assert(v0.queries[m].step == mq.step && v0.queries[m].kind == mq.kind);
        let req = v0.issued[seq];
        assert(req.kind == crate::protocol::Kademlia::node_inv::step_kind(v0.queries[m]));
        assert(req.kind is Put);
        assert(spec::request_matches(req.kind, pkt.body));
        assert(!crate::protocol::Kademlia::lookup_defs::lookup_kind(req.kind));
        assert(req.step == mq.step);
        assert(mq.active);
        assert(v0.pending.contains_key(seq));
        assert(v0.pending[seq] == req);
        assert(snode::accepted_response(v0, pkt));
        let t = crate::ports::kad::surface::transport::decoded_at(pkt);
        let s2 = snode::answered(v0, pkt, t);
        let a = s2.queries[m];
        // the target acknowledges once (`puts_ok`): it is not listed yet
        reveal(puts_ok);
        assert(put_targets_ok(q0, m, v0.pending, iss));
        assert(!acks_of(q0.spec_info()).contains(rk));
        let (success0, quorum0) = match q0.spec_info() {
            QueryInfo::PutRecord { phase: PutRecordPhase::PutRecord { success, .. }, quorum, .. } => (success, quorum),
            _ => arbitrary(),
        };
        let success1 = match q1.spec_info() {
            QueryInfo::PutRecord { phase: PutRecordPhase::PutRecord { success, .. }, .. } => success,
            _ => arbitrary(),
        };
        assert(!success0@.contains(src)) by {
            if success0@.contains(src) {
                let k = choose|k: int| 0 <= k < success0@.len() && success0@[k] == src;
                assert(success0@.map_values(|p: PeerId| peer_rank(p))[k] == rk);
            }
        }
        assert(success1@ == success0@.push(src));
        assert(success1@.no_duplicates());
        assert(acks_of(q1.spec_info()) =~= acks_of(q0.spec_info()).insert(rk)) by {
            assert(success1@.map_values(|p: PeerId| peer_rank(p)) =~= success0@.map_values(|p: PeerId| peer_rank(p)).push(rk));
            success0@.map_values(|p: PeerId| peer_rank(p)).lemma_push_to_set_commute(rk);
        }
        assert(a == (spec::Query { acks: acks_of(q0.spec_info()).insert(rk), ..query_view(q0, mq) }));
        assert(query_view(q1, a) == a);
        assert(pq_ok(q1, a));
        assert(publishes_among_closest(q1, a, c));
        let meta1 = meta.insert(m, a);
        lemma_pool_set(p0, p1, qid, meta, a, c);
        assert(queries_view(p1, meta1) =~= s2.queries);
        // `puts_ok` after: the acknowledging target was emitted, and no other pending request goes to it
        let pend1 = s2.pending;
        assert forall|q: QueryId| #[trigger] p1.pool().contains_key(q)
            && (p1.pool()[q].spec_info() matches QueryInfo::PutRecord { phase: PutRecordPhase::PutRecord { .. }, .. })
            implies put_targets_ok(p1.pool()[q], q.idx(), pend1, iss) by {
            if q != qid {
                assert(p0.pool().contains_key(q));
                assert(put_targets_ok(p0.pool()[q], q.idx(), v0.pending, iss));
            } else {
                let em = q0.emitted().map(|p: PeerId| peer_rank(p));
                assert(em.contains(rk));
                assert forall|s3: nat| #[trigger] pend1.contains_key(s3) && pend1[s3].query == m && pend1[s3].kind is Put
                    implies !acks_of(q1.spec_info()).contains(pend1[s3].peer) by {
                    assert(s3 != seq && v0.pending.contains_key(s3));
                    assert(iss.contains_key(s3) && iss[s3] == v0.pending[s3]);
                    assert(iss.contains_key(seq));
                }
            }
        }
        assert(puts_ok(p1, pend1, iss));
        let fs = seq![gl::Field::Pending(s2.pending), gl::Field::Queries(s2.queries), gl::Field::Outputs(s2.outputs)];
        assert(gl::apply_sets(v0, fs) == s2) by {
            assert(fs.drop_last().drop_last().drop_last() =~= Seq::<gl::Field>::empty());
            assert(gl::apply_sets(v0, fs.drop_last().drop_last().drop_last()) == v0);
            assert(fs.drop_last().drop_last() =~= seq![gl::Field::Pending(s2.pending)]);
            assert(gl::apply_sets(v0, fs.drop_last().drop_last()) == (snode::Node { pending: s2.pending, ..v0 }));
            assert(gl::apply_sets(v0, fs.drop_last()) == (snode::Node { pending: s2.pending, queries: s2.queries, ..v0 }));
        }
        let ps = Seq::<spec::Packet>::empty();
        assert(ps.to_set() =~= Set::<spec::Packet>::empty());
        gl::lemma_full_seg(c, id, b0.glog@@, t, Some(pkt), fs, ps, snode::Step::RecvResponse);
        // [port, K3-4b] the answered request is the publication's, and the publication waits for no candidate
        assert forall|q: QueryId| #[trigger] p1.pool().contains_key(q) implies p0.pool().contains_key(q)
            && shrinks(p0.pool()[q], p1.pool()[q]) by {
            if q != qid { assert(p1.pool()[q] == p0.pool()[q]); }
        }
        assert(s2.pending == v0.pending.remove(seq));
        assert forall|s3: nat| #[trigger] v0.pending.contains_key(s3) implies (s2.pending.contains_key(s3)
            && s2.pending[s3] == v0.pending[s3]) || !waited(p1, v0.pending[s3].query, v0.pending[s3].peer) by {
            if s3 == seq {
                assert forall|q: QueryId| #[trigger] p1.pool().contains_key(q) && q.idx() == m implies q == qid by {
                    QueryId::lemma_idx_injective(q, qid);
                }
            }
        }
        lemma_waits(p0, p1, v0.pending, s2.pending);
        (gl::full_seg(b0.glog@@, t, Some(pkt), fs, ps, snode::Step::RecvResponse), s2.pending, meta1)
    }

    /// [port, K3-5] What a PUT_VALUE echo logs: an acknowledgement (`lemma_put_ack`) for a publication in its second phase;
    /// otherwise as any response (`lemma_response`: a lookup cannot have issued the request a PUT_VALUE echo answers, KG28).
    proof fn lemma_put_response(b0: Self, p1: QueryPool, qid: QueryId, src: PeerId, body: spec::Body, ph: usize,
        h: Seq<crate::ports::kad::surface::inputs::Input>, tok: crate::ports::kad::surface::inputs::Input)
        -> (r: (Seq<gl::Entry>, Map<nat, spec::Request>, Map<spec::QueryId, spec::Query>, Seq<spec::Output>))
        requires b0.inv(), Self::put_responded(b0.queries, p1, qid, src), body is PutValueResp,
            crate::ports::kad::surface::transport::response_premise(b0.node_view(), src, qid.idx(), ph as nat, body, None), // [A17b, KG2] the host's premise
            b0.queries.pool().contains_key(qid) ==> b0.queries.pool()[qid].spec_phase() == ph, // [fix, KAD-02] the dispatcher's check
            b0.queries.pool().contains_key(qid) ==> body_matches(b0.queries.pool()[qid].spec_info(), body, None), // [fix, KAD-01]
            // [IOMatch-in] the input record `h` reads as every packet the response could be
            crate::ports::kad::surface::inputs::recv_ok(b0.gid(), h, b0.glog@@),
            forall|p: spec::Packet| #[trigger] crate::ports::kad::surface::transport::response_pkt(b0.node_view(), src, qid.idx(), ph as nat, body, None, p)
                ==> crate::ports::kad::surface::inputs::reads_in(b0.gid(), h, p),
            // [8.6] and the event `tok` handed in at this call reads as each
            forall|p: spec::Packet| #[trigger] crate::ports::kad::surface::transport::response_pkt(b0.node_view(), src, qid.idx(), ph as nat, body, None, p)
                ==> crate::ports::kad::surface::inputs::reads(b0.gid(), tok, p),
        ensures
            crate::ports::kad::surface::inputs::recv_ok(b0.gid(), h, r.0), // [IOMatch-in]
            crate::ports::kad::surface::inputs::rx_new(b0.gid(), tok, b0.glog@@, r.0), // [8.6] what the log gained consumes only what `tok` reads as
            query_inv(p1, r.2, b0.gcfg@), puts_ok(p1, r.1, b0.gissued()),
            gl::log_inv(b0.gcfg@, b0.gid(), r.0), gl::fully_closed(r.0), gl::log_grows(b0.glog@@, r.0),
            gl::replay(b0.gid(), r.0) == (snode::Node { pending: r.1, queries: queries_view(p1, r.2), outputs: r.3, ..b0.node_view() }),
            waits_ok(p1, r.1), // [port, K3-4b]
    {
        broadcast use crate::ports::kad::surface::inputs::group_rx; // [8.6]
        let p0 = b0.queries;
        if p0.pool().contains_key(qid)
            && (p0.pool()[qid].spec_info() matches QueryInfo::PutRecord { phase: PutRecordPhase::PutRecord { .. }, .. }) {
            let r = Self::lemma_put_ack(b0, p1, qid, src, body, ph, h, tok);
            (r.0, r.1, r.2, b0.node_view().outputs)
        } else {
            if p0.pool().contains_key(qid) {
                lemma_pool_pq_ok(p0, b0.gqueries_of(), b0.gcfg@, qid);
                let q0 = p0.pool()[qid];
                let q1 = p1.pool()[qid];
                assert(learn_set(q0.cands(), peer_rank(src), Set::empty())
                    == learn_set(q0.cands(), peer_rank(src), Seq::<spec::PeerId>::empty().to_set().remove(b0.gid()))) by {
                    assert(Seq::<spec::PeerId>::empty().to_set().remove(b0.gid()) =~= Set::<spec::PeerId>::empty());
                }
            }
            assert(Seq::<spec::PeerId>::empty().to_set().remove(b0.gid()) =~= Set::<spec::PeerId>::empty());
            assert(Self::responded(p0, p1, qid, src, Set::empty()));
            let r = Self::lemma_response(b0, p1, qid, src, body, None, Set::empty(), Seq::empty(), ph, h, tok);
            Self::lemma_responded_puts(p0, p1, qid, src, Set::empty(), b0.gpending(), r.1, b0.gissued());
            r
        }
    }

    /// [port, K3-5, I] Logs a PUT_VALUE echo (`lemma_put_response`). Ghost state only; restores the invariant.
    fn log_put_response(&mut self, Ghost(tok): Ghost<crate::ports::kad::surface::inputs::Input>,
        Ghost(b0): Ghost<Self>, Ghost(qid): Ghost<QueryId>, Ghost(src): Ghost<PeerId>,
        Ghost(body): Ghost<spec::Body>, Ghost(ph): Ghost<usize>)
        requires
            old(self).handed(tok), // [A24, KIO] the entry crossed the event: it is the receive record's last
            b0.queries.pool().contains_key(qid) ==> b0.queries.pool()[qid].spec_phase() == ph, // [fix, KAD-02] the dispatcher's check
            b0.queries.pool().contains_key(qid) ==> body_matches(b0.queries.pool()[qid].spec_info(), body, None), // [fix, KAD-01]
            b0.inv(),
            *old(self) == (Behaviour { queries: old(self).queries, ..b0 }),
            Self::put_responded(b0.queries, old(self).queries, qid, src), body is PutValueResp,
            crate::ports::kad::surface::transport::response_premise(b0.node_view(), src, qid.idx(), ph as nat, body, None), // [A17b, KG2] the host's premise
            // [IOMatch-in] the event reads as every packet the response could be
            forall|p: spec::Packet| #[trigger] crate::ports::kad::surface::transport::response_pkt(b0.node_view(), src, qid.idx(), ph as nat, body, None, p)
                ==> crate::ports::kad::surface::inputs::reads(b0.gid(), tok, p),
        ensures
            self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            crate::ports::kad::surface::inputs::rx_new(self.gid(), tok, old(self).log_of(), self.log_of()), // [8.6] what it consumes, the event handed in reads as
            *self == (Behaviour { glog: self.glog, ..*old(self) }),
    {
        broadcast use crate::ports::kad::surface::inputs::group_rx; // [8.6]
        proof { lemma_boot_ok(b0.queries, b0.bootstrap_status, old(self).queries, old(self).bootstrap_status); } // [port, K7-1]
        proof { // [IOMatch-in] the event enters the record; every packet the response could be is read in it
            assert forall|p: spec::Packet| #[trigger] crate::ports::kad::surface::transport::response_pkt(b0.node_view(), src, qid.idx(), ph as nat, body, None, p)
                implies crate::ports::kad::surface::inputs::reads_in(b0.gid(), self.grecvd@@, p) by {
                crate::ports::kad::surface::inputs::lemma_reads_last(b0.gid(), self.grecvd@@, p);
            }
        }
        let ghost r = Self::lemma_put_response(b0, self.queries, qid, src, body, ph, self.grecvd@@, tok);
        proof { let gl_to = r.0; let gl_c = self.gcfg@; let gl_id = self.gid(); glog_to(self.glog.borrow_mut(), gl_c, gl_id, gl_to); } // [A21]
        proof { lemma_gqueries_norm(*self, r.2); } // [ghost-mirrors] the replay's queries are r.2 as the pool reads it
        proof {
            Self::lemma_put_frames(b0.queries, self.queries, qid, src, self.local_peer_id, self.store.providers_view(), b0.gid());
            assert(self.node_view() == (snode::Node { pending: r.1, queries: queries_view(self.queries, r.2), outputs: r.3, ..b0.node_view() }));
        }
    }

    /// [port, K3-5] A PUT_VALUE echo keeps the pool's provider announcements and publications.
    proof fn lemma_put_frames(p0: QueryPool, p1: QueryPool, qid: QueryId, src: PeerId,
        me: PeerId, pv: Map<(spec::Key, spec::PeerId), ProviderRecord>, id: spec::PeerId)
        requires Self::put_responded(p0, p1, qid, src), announce_ok(p0, me),
        ensures announce_ok(p1, me),
    {
        assert forall|q: QueryId| #[trigger] p1.pool().contains_key(q) implies
            (p0.pool().contains_key(q) && p1.pool()[q].spec_info() == p0.pool()[q].spec_info())
            || (p1.pool()[q].spec_info() is PutRecord) by {
            assert(p0.pool().contains_key(q));
        }
        lemma_announce_frame(p0, p1, me);
    }

    /// [port, K3-5, I] Logs a response event (`lemma_response`). Ghost state only; restores the invariant.
    fn log_response(&mut self, Ghost(tok): Ghost<crate::ports::kad::surface::inputs::Input>,
        Ghost(b0): Ghost<Self>, Ghost(qid): Ghost<QueryId>, Ghost(src): Ghost<PeerId>,
        Ghost(body): Ghost<spec::Body>, Ghost(record): Ghost<Option<Record>>, Ghost(cs): Ghost<Set<spec::PeerId>>,
        Ghost(rs): Ghost<Seq<spec::PeerId>>, Ghost(ph): Ghost<usize>)
        requires
            old(self).handed(tok), // [A24, KIO] the entry crossed the event: it is the receive record's last
            b0.queries.pool().contains_key(qid) ==> b0.queries.pool()[qid].spec_phase() == ph, // [fix, KAD-02] the dispatcher's check
            b0.queries.pool().contains_key(qid) ==> body_matches(b0.queries.pool()[qid].spec_info(), body, record), // [fix, KAD-01]
            b0.inv(),
            *old(self) == (Behaviour { queries: old(self).queries, queued_events: old(self).queued_events, ..b0 }),
            queue_ok_seq(b0.queued_events@, b0.gid(), b0.glog@@), // [outputs] the queue at entry, certified against b0's log
            // [outputs, K3-10] the arm may have queued the application event the reply's output answers, and nothing else
            forall|i: int| 0 <= i < b0.queued_events@.len() ==> #[trigger] old(self).queued_events@[i] == b0.queued_events@[i],
            old(self).queued_events@.len() == b0.queued_events@.len()
                || (old(self).queued_events@.len() == b0.queued_events@.len() + 1
                    && (old(self).queued_events@.last() matches ToSwarm::GenerateEvent(e) && reports_event(e, qid, body, record))
                    && reports_output(b0.queries, qid, peer_rank(src), body, record)),
            Self::responded(b0.queries, old(self).queries, qid, src, cs), cs == rs.to_set().remove(b0.gid()),
            crate::ports::kad::surface::transport::response_premise(b0.node_view(), src, qid.idx(), ph as nat, body, record), // [A17b, KG2] the host's premise
            match body {
                spec::Body::FindNodeResp { closer } => rs == closer,
                spec::Body::GetValueResp { closer, .. } => rs == closer,
                spec::Body::GetProvidersResp { closer, .. } => rs == closer, // [fix, KAD-16]
                _ => rs.len() == 0,
            },
            // [IOMatch-in] the event reads as every packet the response could be
            forall|p: spec::Packet| #[trigger] crate::ports::kad::surface::transport::response_pkt(b0.node_view(), src, qid.idx(), ph as nat, body, record, p)
                ==> crate::ports::kad::surface::inputs::reads(b0.gid(), tok, p),
        ensures
            self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            crate::ports::kad::surface::inputs::rx_new(self.gid(), tok, old(self).log_of(), self.log_of()), // [8.6] what it consumes, the event handed in reads as
            *self == (Behaviour { glog: self.glog, ..*old(self) }),
    {
        broadcast use crate::ports::kad::surface::inputs::group_rx; // [8.6]
        proof { lemma_boot_ok(b0.queries, b0.bootstrap_status, old(self).queries, old(self).bootstrap_status); } // [port, K7-1]
        proof { // [IOMatch-in] the event enters the record; every packet the response could be is read in it
            assert forall|p: spec::Packet| #[trigger] crate::ports::kad::surface::transport::response_pkt(b0.node_view(), src, qid.idx(), ph as nat, body, record, p)
                implies crate::ports::kad::surface::inputs::reads_in(b0.gid(), self.grecvd@@, p) by {
                crate::ports::kad::surface::inputs::lemma_reads_last(b0.gid(), self.grecvd@@, p);
            }
        }
        let ghost r = Self::lemma_response(b0, self.queries, qid, src, body, record, cs, rs, ph, self.grecvd@@, tok);
        proof { let gl_to = r.0; let gl_c = self.gcfg@; let gl_id = self.gid(); glog_to(self.glog.borrow_mut(), gl_c, gl_id, gl_to); } // [A21]
        proof { lemma_gqueries_norm(*self, r.2); } // [ghost-mirrors] the replay's queries are r.2 as the pool reads it
        proof { // [outputs, K3-10] the queue: its entries at entry against the grown log, the arm's event against the output recorded
            crate::ports::kad::surface::transport::lemma_queue_ok_grows(b0.queued_events@, b0.gid(), b0.glog@@, self.glog@@);
            let q1 = self.queued_events@;
            assert forall|i: int| 0 <= i < q1.len() implies entry_ok(#[trigger] q1[i], self.gid(), self.glog@@) by {
                if i < b0.queued_events@.len() {
                    assert(q1[i] == b0.queued_events@[i]);
                } else {
                    if let ToSwarm::GenerateEvent(e) = q1[i] {
                        let p = |o: spec::Output| response_output(o, qid, body, record);
                        assert(crate::ports::kad::surface::outputs::output_recorded(self.glog@@, b0.glog@@.len() as int + 3, p));
                        let o = crate::ports::kad::surface::outputs::recorded(self.glog@@, b0.glog@@.len() as int + 3).unwrap();
                        assert(response_output(o, qid, body, record));
                        assert(reports_event(e, qid, body, record));
                        crate::ports::kad::surface::outputs::lemma_event_ok_witness(e, self.glog@@, b0.glog@@.len() as int + 3, o);
                    }
                }
            }
        }
        proof {
            Self::lemma_responded_puts(b0.queries, self.queries, qid, src, cs, b0.gpending(), r.1, b0.gissued()); // [port, K3-5]
            Self::lemma_responded_frames(b0.queries, self.queries, qid, src, cs, self.local_peer_id,
                self.store.providers_view(), b0.gid());
            assert(self.node_view() == (snode::Node { pending: r.1, queries: queries_view(self.queries, r.2), outputs: r.3, ..b0.node_view() }));
        }
    }

    /// [port, K3-5] A response keeps `puts_ok` (only a lookup's info changes, and no publication emits).
    proof fn lemma_responded_puts(p0: QueryPool, p1: QueryPool, qid: QueryId, src: PeerId, cs: Set<spec::PeerId>,
        pend0: Map<nat, spec::Request>, pend1: Map<nat, spec::Request>, iss: Map<nat, spec::Request>)
        requires
            Self::responded(p0, p1, qid, src, cs), puts_ok(p0, pend0, iss),
            forall|seq: nat| #[trigger] pend1.contains_key(seq) ==> pend0.contains_key(seq) && pend1[seq] == pend0[seq],
        ensures puts_ok(p1, pend1, iss),
    {
        assert forall|q: QueryId| #[trigger] p1.pool().contains_key(q)
            && (p1.pool()[q].spec_info() matches QueryInfo::PutRecord { phase: PutRecordPhase::PutRecord { .. }, .. })
            implies p0.pool().contains_key(q) && p1.pool()[q].spec_info() == p0.pool()[q].spec_info()
                && p1.pool()[q].emitted() == p0.pool()[q].emitted() by {
            assert(p0.pool().contains_key(q));
        }
        lemma_puts_frame(p0, p1, pend0, pend1, iss);
    }

    /// [port, K3-5] A response keeps the pool's provider announcements (`announce_ok`).
    proof fn lemma_responded_frames(p0: QueryPool, p1: QueryPool, qid: QueryId, src: PeerId, cs: Set<spec::PeerId>,
        me: PeerId, pv: Map<(spec::Key, spec::PeerId), ProviderRecord>, id: spec::PeerId)
        requires Self::responded(p0, p1, qid, src, cs), announce_ok(p0, me),
        ensures announce_ok(p1, me),
    {
        assert forall|q: QueryId| #[trigger] p1.pool().contains_key(q) implies
            (p0.pool().contains_key(q) && p1.pool()[q].spec_info() == p0.pool()[q].spec_info())
            || (p1.pool()[q].spec_info() is GetRecord || p1.pool()[q].spec_info() is GetProviders) by {
            assert(p0.pool().contains_key(q));
        }
        lemma_announce_frame(p0, p1, me);
    }

    /// [port, K3-5, T13-shell] The body of `NetworkBehaviour::on_connection_handler_event` (the trait method calls this: a
    /// trait method takes no precondition).
    #[verifier::spinoff_prover] // [port, K3-5] a separate solver
    #[verifier::rlimit(40)] // [port, K3-5] eleven arms
    fn on_connection_handler_event_k3(&mut self, source: PeerId, connection: ConnectionId, event: HandlerEvent)
        requires old(self).inv(), old(self).event_premise(source, &event), // [A17] KG27, KG2: the host's premise of the event
        ensures self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            // [A24, KIO] the event is handed in: the receive record gains it, with its source; a served request's
            // reply is handed out
            crate::protocol::ghost_log_io::recvd_gains(old(self).recvd_of(), self.recvd_of(), seq![(source, event)]),
            crate::ports::kad::surface::io::sent_some(old(self).sent_of(), self.sent_of()),
            // [contract-framework 8.6] against the log: the reply handed out, if any, is a `Send` the log holds
            crate::ports::kad::surface::io::sent_step(self.gid(), old(self).sent_of(), self.sent_of(), self.log_of()),
            // [contract-framework 8.6] against the log: every packet a segment consumed in this call, the event handed in reads as
            crate::ports::kad::surface::inputs::rx_step(self.gid(), old(self).recvd_of(), self.recvd_of(), old(self).log_of(), self.log_of()),
    {
        broadcast use crate::ports::kad::surface::inputs::group_rx; // [8.6] quiet growth chains with the one consuming segment
        broadcast use crate::ports::kad::surface::io::lemma_sent_step; // [8.6] the step's send half, from `inv`'s `tx_ok`
        let ghost ev0 = event; // [A17b] the event as the host handed it: its premise is stated of this one
        // [A24, KIO] The receive wrapper: the event crosses, with its source, before anything else. `tok` names the
        // record's entry for the arms that have the log consume a packet the event reads as.
        let ghost tok = (source, event);
        proof {
            let ghost r0 = self.grecvd@@;
            self.grecvd.borrow_mut().cross(seq![tok]);
            assert(r0 + seq![tok] =~= r0.push(tok));
            crate::ports::kad::surface::inputs::lemma_recv_ok_more(self.gid(), r0, tok, self.glog@@);
            crate::ports::kad::surface::io::lemma_sent_some_same(self.gsent@@);
        }
        // [fix, KAD-02] The outcome of a request is taken only by the phase of the query that sent it; the outcome of a
        // request of a phase that has ended (a bootstrap's earlier phase, a publication's lookup) is dropped. Upstream
        // matched an outcome to its query by the query's identifier alone, which a query keeps across its phases.
        let response_id = match &event {
            HandlerEvent::FindNodeRes { query_id, .. } => Some(*query_id),
            HandlerEvent::GetProvidersRes { query_id, .. } => Some(*query_id),
            HandlerEvent::GetRecordRes { query_id, .. } => Some(*query_id),
            HandlerEvent::PutRecordRes { query_id, .. } => Some(*query_id),
            HandlerEvent::QueryError { query_id, .. } => Some(*query_id),
            _ => None,
        };
        if let Some(id) = response_id {
            if let Some(query) = self.queries.get(&id.query) {
                if query.phase != id.phase {
                    proof { crate::ports::kad::surface::inputs::lemma_rx_step(self.gid(), tok, old(self).recvd_of(), self.recvd_of(), old(self).log_of(), self.log_of()); } // [8.6]
                    return;
                }
            }
        }
        // [fix, KAD-01] A reply that does not answer the request it is for (a reply of another kind, a GET_VALUE record
        // for another key, a PUT_VALUE echo of another record) is that request's failure, as an unexpected message
        // from the handler is. Upstream took it as the answer.
        let mismatch = match response_id {
            Some(id) => match self.queries.get(&id.query) {
                Some(query) => !query.info.matches_response(&event),
                None => false,
            },
            None => false,
        };
        let event = match response_id {
            Some(id) => if mismatch { HandlerEvent::QueryError { error: HandlerQueryErr::UnexpectedMessage, query_id: id } } else { event },
            None => event,
        };
        let ghost ev = event; // [fix, KAD-01] the event as the arms take it
        match event {
            HandlerEvent::ProtocolConfirmed { endpoint } => {
                // [port, K3-5, T9-call] `debug_assert!(..)` -> the forward `debug_assert_k3`
                crate::ports::kad::shims::std_specs::debug_assert_k3(self.connected_peers.contains(&source));
                // The remote's address can only be put into the routing table,
                // and thus shared with other nodes, if the local node is the dialer,
                // since the remote address on an inbound connection may be specific
                // to that connection (e.g. typically the TCP port numbers).
                let address = match endpoint {
                    ConnectedPoint::Dialer { address, .. } => Some(address),
                    ConnectedPoint::Listener { .. } => None,
                };
                // [port, K3-5, I] a peer that confirms the protocol on a connection the node dialed runs in server mode:
                // KG27, the host's premise of this event (`event_premise`, `surface/scope.rs`; it was an unconditional axiom)

                self.connection_updated(source, address, NodeStatus::Connected);
            }

            HandlerEvent::ProtocolNotSupported { endpoint } => {
                let address = match endpoint {
                    ConnectedPoint::Dialer { address, .. } => Some(address),
                    ConnectedPoint::Listener { .. } => None,
                };
                self.connection_updated(source, address, NodeStatus::Disconnected);
            }

            HandlerEvent::FindNodeReq { key, request_id } => {
                // [port, K3-5, I] the FIND_NODE packet the handler delivered (KG2); the table before the walk
                let ghost b0 = *self;
                let ghost src = peer_rank(source);
                let ghost kb = crate::ports::kad::kbucket::kb_of(key@);
                let ghost mut pkt: spec::Packet = arbitrary();
                proof {
                    pkt = crate::ports::kad::surface::transport::axiom_inbound_find_node(source, self.gid(), key@, request_id);
                    crate::ports::kad::kbucket::axiom_borrow_vec(key);
                }
                // [port, K3-5, T9-call] `.collect::<Vec<_>>()` -> the forward `collect_vec`
                let closer_peers = crate::ports::kad::shims::std_specs::collect_vec(self
                    .find_closest_local_peers(&kbucket::Key::new(key), &source));
                // [port, K3-5, I] the walk's maintenance, then one segment: `ServeFindNode`
                let ghost b1 = *self;
                let ghost closer = closer_peers@.map_values(|p: KadPeer| peer_rank(p.node_id));
                proof { b0.lemma_walked_inv(self); }
                self.catch_up();
                proof {
                    self.lemma_closest_of_frame(&b1, kb, src, 20);
                    self.lemma_serves_closest(kb, src);
                }
                let ghost vs = self.node_view(); // [outputs] the node the reply is from
                self.log_serve(Ghost(tok), Ghost(pkt), Ghost(spec::Body::FindNodeResp { closer }), Ghost(self.gnow@),
                    Ghost(snode::Step::ServeFindNode { closer }));

                let ghost gin = Event::InboundRequest { request: InboundRequest::FindNode { num_closer_peers: closer_peers.len() } }; // [KCH] the event, named for its binding
                self.queued_events
                    .push_back(ToSwarm::GenerateEvent(Event::InboundRequest {
                        request: InboundRequest::FindNode {
                            num_closer_peers: closer_peers.len(),
                        },
                    }));

                let ghost ev = HandlerIn::FindNodeRes { closer_peers, request_id }; // [outputs]
                proof { // [SR] the reply is recorded (its segment certified) before it is handed out
                    crate::ports::kad::surface::transport::lemma_sent_ok_of_recorded(self.gid(), self.glog@@,
                        snode::reply(vs, pkt, spec::Body::FindNodeResp { closer }, self.gnow@), source, ev);
                }
                let ghost gp = snode::reply(vs, pkt, spec::Body::FindNodeResp { closer }, self.gnow@); // [A24, KIO] the reply's packet, for the send record
                let ghost gid0 = self.gid();   // [SR] read before the queue is borrowed
                hand_out(&mut self.queued_events, &self.glog, Tracked(self.gsent.borrow_mut()), ToSwarm::NotifyHandler {   // [port, SR] `self.queued_events.push_back`
                    peer_id: source,
                    handler: NotifyHandler::One(connection),
                    event: HandlerIn::FindNodeRes {
                        closer_peers,
                        request_id,
                    },
                }, Ghost(gid0), Ghost(gp));
                proof { // [outputs] the reply queued is the segment's send
                    crate::ports::kad::surface::transport::lemma_sent_ok_of_recorded(self.gid(), self.glog@@,
                        snode::reply(vs, pkt, spec::Body::FindNodeResp { closer }, self.gnow@), source, ev);
                    crate::ports::kad::surface::outputs::lemma_inbound_ok_reply(gin, self.glog@@, snode::reply(vs, pkt, spec::Body::FindNodeResp { closer }, self.gnow@)); // [KCH] the event reports the reply recorded
                    assert(self.queued_events@[self.queued_events@.len() - 2] == ToSwarm::<Event, HandlerIn>::GenerateEvent(gin));
                    lemma_queue_extend(old(self).queued_events@, self.queued_events@, self.gid(), old(self).glog@@, self.glog@@);
                }
            }

            HandlerEvent::FindNodeRes {
                closer_peers,
                query_id,
            } => {
                let (query_id, ph) = (query_id.query, query_id.phase); // [fix, KAD-02] the query, and the phase that sent the request
                let ghost b0 = *self; // [port, K3-5, I]
                proof { lemma_query_cfg(self.queries, self.gqueries_of(), self.gcfg@); }
                // [port, K3-5, T9-call] `closer_peers.iter()` -> the references, collected (`refs_k3`)
                let peers = crate::ports::kad::shims::std_specs::refs_k3(&closer_peers);
                let ghost peers_v = peers@;
                let ghost cs = reported(peers@, self.local_peer_id);
                let candidates = peers.len(); // [fix, KAD-16] all of them
                self.discovered_k3(&query_id, &source, peers, candidates);
                proof { assert(peers_v.take(candidates as int) =~= peers_v); }
                // [port, K3-5, I] one segment: `RecvResponse` (FIND_NODE)
                let ghost closer = closer_peers@.map_values(|p: KadPeer| peer_rank(p.node_id));
                proof { Self::lemma_learnt_responded(b0.queries, b0.queries, self.queries, query_id, source, cs, b0.gqueries_of(), b0.gcfg@); }
                proof { lemma_reported_refs(peers_v, closer_peers@, self.local_peer_id, Seq::empty()); }
                proof { // [A17b, KG2] the host's premise of this event, at the node's view at entry
                    assert(ev == ev0);
                    assert(closer =~= crate::ports::kad::surface::scope::closer_of(closer_peers@));
                }
                self.log_response(Ghost(tok), Ghost(b0), Ghost(query_id), Ghost(source), Ghost(spec::Body::FindNodeResp { closer }),
                    Ghost(None), Ghost(cs), Ghost(closer), Ghost(ph));
            }

            HandlerEvent::GetProvidersReq { key, request_id } => {
                // [port, K3-5, I] the GET_PROVIDERS packet the handler delivered (KG2)
                let ghost src = peer_rank(source);
                let ghost kb = crate::ports::kad::kbucket::kb_of(key@);
                let ghost mut pkt: spec::Packet = arbitrary();
                proof { pkt = crate::ports::kad::surface::transport::axiom_inbound_get_providers(source, self.gid(), key, request_id); }
                let provider_peers = self.provider_peers(&key, &source);
                // [port, K3-5, I] the reading the reply's providers were all live at
                let ghost t = choose|t: nat| #[trigger] providers_live(self.node_view(), crate::ports::kad::surface::views::key_view(key),
                    provider_peers@, t);
                let ghost b0 = *self;
                proof { crate::ports::kad::kbucket::axiom_borrow_record_key(key); }
                // [port, K3-5, T9-call] `.collect::<Vec<_>>()` -> the forward `collect_vec`
                let closer_peers = crate::ports::kad::shims::std_specs::collect_vec(self
                    .find_closest_local_peers(&kbucket::Key::new(key), &source));
                // [port, K3-5, I] the walk's maintenance, then one segment: `ServeGetProviders`
                let ghost b1 = *self;
                let ghost closer = closer_peers@.map_values(|p: KadPeer| peer_rank(p.node_id));
                let ghost provs = provider_peers@.map_values(|p: KadPeer| peer_rank(p.node_id)).to_set();
                proof { b0.lemma_walked_inv(self); }
                self.catch_up();
                proof {
                    self.lemma_closest_of_frame(&b1, kb, src, 20);
                    self.lemma_serves_closest(kb, src);
                    assert(self.node_view().providers == b0.node_view().providers);
                    assert forall|p: spec::PeerId| #[trigger] provs.contains(p) implies
                        self.node_view().providers.contains_key((crate::ports::kad::surface::views::key_view(key), p))
                        && spec::live(self.node_view().providers[(crate::ports::kad::surface::views::key_view(key), p)].expires, t) by {
                        let pr = provider_peers@.map_values(|p: KadPeer| peer_rank(p.node_id));
                        let j = choose|j: int| 0 <= j < pr.len() && #[trigger] pr[j] == p;
                        assert(peer_rank(provider_peers@[j].node_id) == p);
                    }
                }
                proof {
                    let s = self.node_view();
                    assert(pkt.dst == s.id);
                    assert(crate::protocol::Kademlia::routing::closest_reply(self.gcfg@, s, crate::ports::kad::surface::views::key_view(key), closer, pkt.src));
                    assert(snode::node_step(self.gcfg@, t, s, s, Some(pkt),
                        set![snode::reply(s, pkt, spec::Body::GetProvidersResp { providers: provs, closer }, t)],
                        snode::Step::ServeGetProviders { providers: provs, closer }));
                }
                let ghost vs = self.node_view(); // [outputs] the node the reply is from
                self.log_serve(Ghost(tok), Ghost(pkt), Ghost(spec::Body::GetProvidersResp { providers: provs, closer }), Ghost(t),
                    Ghost(snode::Step::ServeGetProviders { providers: provs, closer }));

                let ghost gin = Event::InboundRequest { request: InboundRequest::GetProvider { num_closer_peers: closer_peers.len(), num_provider_peers: provider_peers.len() } }; // [KCH] the event, named for its binding
                self.queued_events
                    .push_back(ToSwarm::GenerateEvent(Event::InboundRequest {
                        request: InboundRequest::GetProvider {
                            num_closer_peers: closer_peers.len(),
                            num_provider_peers: provider_peers.len(),
                        },
                    }));

                let ghost ev = HandlerIn::GetProvidersRes { closer_peers, provider_peers, request_id }; // [outputs]
                proof { // [SR] the reply is recorded (its segment certified) before it is handed out
                    crate::ports::kad::surface::transport::lemma_sent_ok_of_recorded(self.gid(), self.glog@@,
                        snode::reply(vs, pkt, spec::Body::GetProvidersResp { providers: provs, closer }, t), source, ev);
                }
                let ghost gp = snode::reply(vs, pkt, spec::Body::GetProvidersResp { providers: provs, closer }, t); // [A24, KIO] the reply's packet, for the send record
                let ghost gid0 = self.gid();   // [SR] read before the queue is borrowed
                hand_out(&mut self.queued_events, &self.glog, Tracked(self.gsent.borrow_mut()), ToSwarm::NotifyHandler {   // [port, SR] `self.queued_events.push_back`
                    peer_id: source,
                    handler: NotifyHandler::One(connection),
                    event: HandlerIn::GetProvidersRes {
                        closer_peers,
                        provider_peers,
                        request_id,
                    },
                }, Ghost(gid0), Ghost(gp));
                proof { // [outputs] the reply queued is the segment's send
                    crate::ports::kad::surface::transport::lemma_sent_ok_of_recorded(self.gid(), self.glog@@,
                        snode::reply(vs, pkt, spec::Body::GetProvidersResp { providers: provs, closer }, t), source, ev);
                    crate::ports::kad::surface::outputs::lemma_inbound_ok_reply(gin, self.glog@@, snode::reply(vs, pkt, spec::Body::GetProvidersResp { providers: provs, closer }, t)); // [KCH] the event reports the reply recorded
                    assert(self.queued_events@[self.queued_events@.len() - 2] == ToSwarm::<Event, HandlerIn>::GenerateEvent(gin));
                    lemma_queue_extend(old(self).queued_events@, self.queued_events@, self.gid(), old(self).glog@@, self.glog@@);
                }
            }

            HandlerEvent::GetProvidersRes {
                closer_peers,
                provider_peers,
                query_id,
            } => {
                let (query_id, ph) = (query_id.query, query_id.phase); // [fix, KAD-02] the query, and the phase that sent the request
                let ghost b0 = *self; // [port, K3-5, I]
                proof { lemma_query_cfg(self.queries, self.gqueries_of(), self.gcfg@); }
                // [port, K3-5, T9-call] `closer_peers.iter().chain(provider_peers.iter())` -> the references, collected
                let peers = crate::ports::kad::shims::std_specs::refs_chain_k3(&closer_peers, &provider_peers);
                let ghost peers_v = peers@;
                // [fix, KAD-16] only the closer peers become lookup candidates (upstream: the providers too); the providers'
                // addresses are still filed in the query, so they can be dialed while it runs
                let candidates = closer_peers.len();
                let ghost cs = reported(peers@.take(candidates as int), self.local_peer_id);
                let taken = self.discovered_k3(&query_id, &source, peers, candidates); // [fix, KAD-18]
                let ghost p_mid = self.queries; // [port, K3-5, I]
                proof { Self::lemma_learnt_responded(b0.queries, b0.queries, p_mid, query_id, source, cs, b0.gqueries_of(), b0.gcfg@); }
                // [fix, KAD-18] the providers are reported only if the query took the reply (upstream reported them also
                // when the query counts the peer as failed)
                if taken {
                    if let Some(query) = self.queries.get_mut(&query_id) {
                        proof { lemma_pool_pq_ok(b0.queries, b0.gqueries_of(), b0.gcfg@, query_id); } // [port, K3-5, I]
                        let stats = *query.stats();
                        // [port, K3-5, T3] `ref key, ref mut providers_found, ref mut step` -> the same bindings through `&mut`
                        if let QueryInfo::GetProviders {
                            key,
                            providers_found,
                            step,
                            ..
                        } = &mut query.info
                        {
                            // [port, T-A17] `+=` aborts instead of wrapping (KG17 was a universal axiom)
                            *providers_found = crate::ports::kad::shims::std_specs::checked_add_usize(*providers_found, provider_peers.len());
                            // [port, K3-5, T9-call] `provider_peers.iter().map(|p| p.node_id).collect()` -> `node_ids_k3`
                            let providers = crate::ports::kad::shims::std_specs::node_ids_k3(&provider_peers);
                            proof { crate::ports::kad::surface::outputs::lemma_ids_ranks(provider_peers@); } // [outputs, K3-10] the providers, as the spec's

                            self.queued_events.push_back(ToSwarm::GenerateEvent(
                                Event::OutboundQueryProgressed {
                                    id: query_id,
                                    result: QueryResult::GetProviders(Ok(
                                        GetProvidersOk::FoundProviders {
                                            key: key.clone(),
                                            providers,
                                        },
                                    )),
                                    step: *step,
                                    stats,
                                },
                            ));
                            *step = step.next();
                        }
                    }
                }
                // [port, K3-5, I] one segment: `RecvResponse` (GET_PROVIDERS)
                let ghost closer = closer_peers@.map_values(|p: KadPeer| peer_rank(p.node_id));
                let ghost provs = provider_peers@.map_values(|p: KadPeer| peer_rank(p.node_id)).to_set();
                proof {
                    if taken { // [fix, KAD-18] otherwise the pool is as learning left it
                        assert(Self::info_changed(p_mid, self.queries, query_id));
                        Self::lemma_info_responded(b0.queries, p_mid, self.queries, query_id, source, cs, b0.gqueries_of(), b0.gcfg@);
                    }
                }
                proof { // [fix, KAD-16] the peers learnt are the closer peers
                    let pc = peers_v.take(candidates as int);
                    assert forall|i: int| 0 <= i < closer_peers@.len() implies *(#[trigger] pc[i]) == closer_peers@[i] by {
                        assert(pc[i] == peers_v[i]);
                    }
                    lemma_reported_refs(pc, closer_peers@, self.local_peer_id, Seq::empty());
                    assert(closer + Seq::<KadPeer>::empty().map_values(|p: KadPeer| peer_rank(p.node_id)) =~= closer);
                }
                proof { // [A17b, KG2] the host's premise of this event, at the node's view at entry
                    assert(ev == ev0);
                    assert(closer =~= crate::ports::kad::surface::scope::closer_of(closer_peers@));
                    assert(provs =~= crate::ports::kad::surface::scope::closer_of(provider_peers@).to_set());
                }
                self.log_response(Ghost(tok), Ghost(b0), Ghost(query_id), Ghost(source),
                    Ghost(spec::Body::GetProvidersResp { providers: provs, closer }), Ghost(None), Ghost(cs), Ghost(closer), Ghost(ph));
            }
            HandlerEvent::QueryError { query_id, error } => {
                let (query_id, ph) = (query_id.query, query_id.phase); // [fix, KAD-02] the query, and the phase that sent the request
                crate::ports::kad::shims::tracing::debug!(
                    peer=%source,
                    query=?query_id,
                    "Request to peer in query failed with {:?}",
                    error
                );
                let ghost b0 = *self; // [port, K3-5, I]
                proof {
                    lemma_query_cfg(self.queries, self.gqueries_of(), self.gcfg@);
                    self.queries.lemma_wf_ids();
                }
                // If the query to which the error relates is still active,
                // signal the failure w.r.t. `source`.
                if let Some(query) = self.queries.get_mut(&query_id) {
                    let ghost q0 = *query; // [port, K7-2, I]
                    query.on_failure(&source);
                    proof { lemma_failure_paths(q0, *query, peer_rank(source)); }
                }
                self.log_request_failed(Ghost(b0), Ghost(query_id), Ghost(source)); // [port, K3-5, I]
            }

            HandlerEvent::AddProvider { key, provider } => {
                // Only accept a provider record from a legitimate peer.
                if provider.node_id != source {
                    proof { crate::ports::kad::surface::inputs::lemma_rx_step(self.gid(), tok, old(self).recvd_of(), self.recvd_of(), old(self).log_of(), self.log_of()); } // [8.6]
                    return;
                }

                self.provider_received(key, provider, Ghost(tok));
            }

            HandlerEvent::GetRecord { key, request_id } => {
                // [port, K3-5, I] the GET_VALUE packet the handler delivered (KG2)
                let ghost kv = crate::ports::kad::surface::views::key_view(key);
                let ghost src = peer_rank(source);
                let ghost kb = crate::ports::kad::kbucket::kb_of(key@);
                let ghost mut pkt: spec::Packet = arbitrary();
                let ghost mut tnow: nat = self.gnow@; // [port, K3-5, I] the clock reading, once it is taken
                let ghost mut ttl: Option<nat> = None; // [port, K3-5, I] the lifetime the reply's record is encoded with
                proof { pkt = crate::ports::kad::surface::transport::axiom_inbound_get_value(source, self.gid(), key, request_id); }
                // Lookup the record locally.
                let record = match self.store.get(&key) {
                    Some(record) => {
                        // [port, K3-5, I] the reading is bound so that ghost code can name it (same evaluation order)
                        let now = Instant::now();
                        proof {
                            tnow = crate::ports::kad::surface::views::time_of(now);
                            crate::ports::kad::surface::transport::axiom_reply_encoded_after(pkt, now);
                        }
                        // [port, K3-5, T9-call] `record.is_expired(..)` (auto-deref) -> through the forward `cow_record_ref`
                        if crate::ports::kad::shims::std_specs::cow_record_ref(&record).is_expired(now) {
                            let ghost log0 = self.glog@@; // [port, K3-5, I]
                            let ghost v0 = self.node_view();
                            self.store.remove(&key);
                            // [port, K3-5, I] one segment: Expire
                            proof {
                                assert(!spec::live(v0.store[kv].expires, tnow));
                                crate::ports::kad::query_log::lemma_expire_log(self.gcfg@, self.gid(), log0, kv, tnow);
                                assert(self.node_view().store =~= v0.store.remove(kv));
                                assert(self.node_view().providers =~= v0.providers);
                                assert(self.node_view().provided =~= v0.provided);
                            }
                            let ghost g0 = self.grec_of(); // [ghost-mirrors] the provenance before the log grows
                            proof { let gl_to = crate::ports::kad::query_log::expire_log(self.gid(), log0, kv, tnow); let gl_c = self.gcfg@; let gl_id = self.gid(); glog_to(self.glog.borrow_mut(), gl_c, gl_id, gl_to); } // [A21]
                            proof {
                                lemma_grec_of(*self, g0);
                                assert(self.node_view().store =~= v0.store.remove(kv));
                            }
                            self.gnow = Ghost(tnow);
                            None
                        } else {
                            // [port, K3-5, T9-call] `record.into_owned()` -> the forward `cow_record_owned`
                            let r = crate::ports::kad::shims::std_specs::cow_record_owned(record);
                            proof {
                                let t_enc = crate::ports::kad::surface::transport::reply_encoded_at(pkt);
                                ttl = crate::ports::kad::surface::transport::proto_ttl(r.expires, t_enc);
                                crate::ports::kad::surface::transport::lemma_proto_ttl_le(r.expires, tnow, t_enc);
                                crate::ports::kad::surface::transport::lemma_encoded_with_lifetime(r.expires, t_enc); // [fix, KAD-05]
                            }
                            self.gnow = Ghost(tnow); // [port, K3-5, I]
                            Some(r)
                        }
                    }
                    None => None,
                };

                // [port, K3-5, I] the table before the walk
                let ghost b0 = *self;
                proof { crate::ports::kad::kbucket::axiom_borrow_record_key(key); }
                // [port, K3-5, T9-call] `.collect::<Vec<_>>()` -> the forward `collect_vec`
                let closer_peers = crate::ports::kad::shims::std_specs::collect_vec(self
                    .find_closest_local_peers(&kbucket::Key::new(key), &source));
                // [port, K3-5, I] the walk's maintenance, then one segment: `ServeGet`
                let ghost b1 = *self;
                let ghost closer = closer_peers@.map_values(|p: KadPeer| peer_rank(p.node_id));
                proof { b0.lemma_walked_inv(self); }
                self.catch_up();
                let ghost v = self.node_view();
                let ghost wrec = match record { Some(_) => Some(snode::wire_of(v.store[kv], ttl)), None => None };
                proof {
                    self.lemma_closest_of_frame(&b1, kb, src, 20);
                    self.lemma_serves_closest(kb, src);
                }
                let ghost vs = self.node_view(); // [outputs] the node the reply is from
                let ghost gvs = self.grec_of(); // [ghost-mirrors] its records' provenance
                self.log_serve(Ghost(tok), Ghost(pkt), Ghost(spec::Body::GetValueResp { record: wrec, closer }), Ghost(tnow),
                    Ghost(snode::Step::ServeGet { ttl, closer }));

                let ghost gin = Event::InboundRequest { request: InboundRequest::GetRecord { num_closer_peers: closer_peers.len(), present_locally: record is Some } }; // [KCH] the event, named for its binding
                self.queued_events
                    .push_back(ToSwarm::GenerateEvent(Event::InboundRequest {
                        request: InboundRequest::GetRecord {
                            num_closer_peers: closer_peers.len(),
                            present_locally: record.is_some(),
                        },
                    }));

                let ghost ev = HandlerIn::GetRecordRes { record, closer_peers, request_id }; // [outputs]
                let ghost rec0 = record;
                proof { // [SR] the reply is recorded (its segment certified) before it is handed out; a served record is
                        // the store's, so its wire copy has its key and value
                    if let Some(r) = rec0 {
                        assert(r == self.store.records_view()[kv]);
                        assert(vs.store[kv] == record_view(self.store.records_view()[kv], gvs[kv]));
                        assert(ttl == crate::ports::kad::surface::transport::proto_ttl(r.expires, crate::ports::kad::surface::transport::reply_encoded_at(pkt)));
                    }
                    crate::ports::kad::surface::transport::lemma_sent_ok_of_recorded(self.gid(), self.glog@@,
                        snode::reply(vs, pkt, spec::Body::GetValueResp { record: wrec, closer }, tnow), source, ev);
                }
                let ghost gp = snode::reply(vs, pkt, spec::Body::GetValueResp { record: wrec, closer }, tnow); // [A24, KIO] the reply's packet, for the send record
                let ghost gid0 = self.gid();   // [SR] read before the queue is borrowed
                hand_out(&mut self.queued_events, &self.glog, Tracked(self.gsent.borrow_mut()), ToSwarm::NotifyHandler {   // [port, SR] `self.queued_events.push_back`
                    peer_id: source,
                    handler: NotifyHandler::One(connection),
                    event: HandlerIn::GetRecordRes {
                        record,
                        closer_peers,
                        request_id,
                    },
                }, Ghost(gid0), Ghost(gp));
                proof { // [outputs] the reply queued is the segment's send; a served record is the store's, so its wire
                        // copy has its key and value
                    if let Some(r) = rec0 {
                        assert(r == self.store.records_view()[kv]);
                        assert(vs.store[kv] == record_view(self.store.records_view()[kv], gvs[kv]));
                        // the lifetime is the record's deadline encoded at the handler's reading
                        assert(ttl == crate::ports::kad::surface::transport::proto_ttl(r.expires, crate::ports::kad::surface::transport::reply_encoded_at(pkt)));
                    }
                    crate::ports::kad::surface::transport::lemma_sent_ok_of_recorded(self.gid(), self.glog@@,
                        snode::reply(vs, pkt, spec::Body::GetValueResp { record: wrec, closer }, tnow), source, ev);
                    crate::ports::kad::surface::outputs::lemma_inbound_ok_reply(gin, self.glog@@, snode::reply(vs, pkt, spec::Body::GetValueResp { record: wrec, closer }, tnow)); // [KCH] the event reports the reply recorded
                    assert(self.queued_events@[self.queued_events@.len() - 2] == ToSwarm::<Event, HandlerIn>::GenerateEvent(gin));
                    lemma_queue_extend(old(self).queued_events@, self.queued_events@, self.gid(), old(self).glog@@, self.glog@@);
                }
            }

            HandlerEvent::GetRecordRes {
                record,
                closer_peers,
                query_id,
            } => {
                let (query_id, ph) = (query_id.query, query_id.phase); // [fix, KAD-02] the query, and the phase that sent the request
                let ghost b0 = *self; // [port, K3-5, I]
                let ghost rec = record;
                proof {
                    lemma_query_cfg(self.queries, self.gqueries_of(), self.gcfg@);
                    self.queries.lemma_wf_ids();
                }
                // [fix, KAD-18] The reply is learnt first, and the query's progress (a record found, or a caching
                // candidate) is recorded and reported only if the query took the reply. Upstream did that first, so also
                // for a peer the query already counts as failed. The statistics reported are those from before the reply,
                // as upstream reports them.
                let stats = match self.queries.get(&query_id) {
                    Some(query) => *query.stats(),
                    None => QueryStats::empty(),
                };
                // [port, K3-5, T9-call] `closer_peers.iter()` -> the references, collected (`refs_k3`)
                let peers = crate::ports::kad::shims::std_specs::refs_k3(&closer_peers);
                let ghost peers_v = peers@;
                let ghost cs = reported(peers@, self.local_peer_id);
                let candidates = peers.len(); // [fix, KAD-16] all of them
                let taken = self.discovered_k3(&query_id, &source, peers, candidates);
                proof { assert(peers_v.take(candidates as int) =~= peers_v); }
                let ghost p_mid = self.queries; // [port, K3-5, I]
                proof { Self::lemma_learnt_responded(b0.queries, b0.queries, p_mid, query_id, source, cs, b0.gqueries_of(), b0.gcfg@); }
                if taken {
                    if let Some(query) = self.queries.get_mut(&query_id) {
                        proof { lemma_pool_pq_ok(b0.queries, b0.gqueries_of(), b0.gcfg@, query_id); } // [port, K3-5, I]
                        if let QueryInfo::GetRecord {
                            key,
                            step,
                            found_a_record,
                            cache_candidates,
                        } = &mut query.info
                        {
                            if let Some(record) = record {
                                *found_a_record = true;
                                let record = PeerRecord {
                                    peer: Some(source),
                                    record,
                                };

                                self.queued_events.push_back(ToSwarm::GenerateEvent(
                                    Event::OutboundQueryProgressed {
                                        id: query_id,
                                        result: QueryResult::GetRecord(Ok(GetRecordOk::FoundRecord(
                                            record,
                                        ))),
                                        step: *step,
                                        stats,
                                    },
                                ));

                                *step = step.next();
                            } else {
                                crate::ports::kad::shims::tracing::trace!(record=?key, %source, "Record not found at source");
                                if let Caching::Enabled { max_peers } = self.caching {
                                    let source_key = kbucket::Key::from(source);
                                    // [port, K3-5, T9-call] `kbucket::Key::from(key.clone())` -> the `From` impl's body, `Key::new`
                                    let target_key = kbucket::Key::new(key.clone());
                                    let distance = source_key.distance(&target_key);
                                    // [port, K3-5, T9-call] the `BTreeMap`'s `insert`, `len`, `pop_last` -> forwards
                                    crate::ports::kad::shims::std_specs::btree_insert_k3(cache_candidates, distance, source);
                                    if crate::ports::kad::shims::std_specs::btree_len_k3(cache_candidates) > max_peers as usize {
                                        crate::ports::kad::shims::std_specs::btree_pop_last_k3(cache_candidates);
                                    }
                                }
                            }
                        }
                    }
                }
                proof {
                    if taken { // [fix, KAD-18] otherwise the pool is as learning left it
                        assert(Self::info_changed(p_mid, self.queries, query_id));
                        Self::lemma_info_responded(b0.queries, p_mid, self.queries, query_id, source, cs, b0.gqueries_of(), b0.gcfg@);
                    }
                }
                // [port, K3-5, I] one segment: `RecvResponse` (GET_VALUE)
                let ghost closer = closer_peers@.map_values(|p: KadPeer| peer_rank(p.node_id));
                proof { lemma_reported_refs(peers_v, closer_peers@, self.local_peer_id, Seq::empty()); }
                proof { // [A17b, KG2] the host's premise of this event, at the node's view at entry
                    assert(ev == ev0);
                    assert(closer =~= crate::ports::kad::surface::scope::closer_of(closer_peers@));
                }
                self.log_response(Ghost(tok), Ghost(b0), Ghost(query_id), Ghost(source),
                    Ghost(spec::Body::GetValueResp { record: None, closer }), Ghost(rec), Ghost(cs), Ghost(closer), Ghost(ph));
            }

            HandlerEvent::PutRecord { record, request_id } => {
                self.record_received(source, connection, request_id, record, Ghost(tok));
            }

            HandlerEvent::PutRecordRes { query_id, .. } => {
                let (query_id, ph) = (query_id.query, query_id.phase); // [fix, KAD-02] the query, and the phase that sent the request
                let ghost b0 = *self; // [port, K3-5, I]
                let ghost body = match ev { HandlerEvent::PutRecordRes { key, value, .. } => spec::Body::PutValueResp {
                    key: crate::ports::kad::surface::views::key_view(key), value: crate::ports::kad::surface::views::value_of(value@) }, _ => arbitrary() };
                proof {
                    lemma_query_cfg(self.queries, self.gqueries_of(), self.gcfg@);
                    self.queries.lemma_wf_ids();
                }
                proof { if self.queries.pool().contains_key(query_id) { lemma_put_phase_fixed(self.queries, self.gqueries_of(), self.gcfg@, query_id); } } // [port, K7-2]
                if let Some(query) = self.queries.get_mut(&query_id) {
                    let ghost q0 = *query; // [port, K3-5, I]
                    // [port, K3-5, T13-shell] `query.on_success(&source, vec![])` -> over no peers (`on_success_collected`)
                    query.on_success_collected(&source, vec![]);
                    let ghost q1 = *query; // [port, K3-5, I]
                    proof {
                        let e = Seq::<PeerId>::empty().map_values(|p: PeerId| peer_rank(p));
                        assert(e =~= Seq::<spec::PeerId>::empty());
                        assert(crate::ports::kad::query::learn_cands(q0.cands(), peer_rank(source), e)
                            =~= learn_set(q0.cands(), peer_rank(source), Set::empty()));
                        // [port, K7-2] the paths: the spec's `learn_paths` over no peers
                        assert forall|c: Map<spec::PeerId, spec::Cand>| #[trigger] crate::ports::kad::query::learn_cands(c, peer_rank(source), e)
                            == learn_set(c, peer_rank(source), Set::empty()) by {
                            assert(crate::ports::kad::query::learn_cands(c, peer_rank(source), e)
                                =~= learn_set(c, peer_rank(source), Set::empty()));
                        }
                        lemma_success_paths(q0, q1, peer_rank(source), e, Set::empty());
                    }
                    if let QueryInfo::PutRecord {
                        phase: PutRecordPhase::PutRecord { success, .. },
                        quorum,
                        ..
                    } = &mut query.info
                    {
                        success.push(source);

                        let quorum = quorum.get();
                        if success.len() >= quorum {
                            let peers = success.clone();
                            proof { query.lemma_iter_frame(&q1); } // [port, K3-5, I]
                            // [port, K3-5, T13-shell] `query.try_finish(peers.iter())` -> `try_finish_k3` (no disjoint paths)
                            let finished = query.try_finish_k3();
                            if !finished {
                                crate::ports::kad::shims::tracing::debug!(
                                    peer=%source,
                                    query=?query_id,
                                    "PutRecord query reached quorum ({}/{}) with response \
                                     from peer but could not yet finish.",
                                    peers.len(),
                                    quorum,
                                );
                            }
                        }
                    }
                    proof {
                        query.lemma_iter_frame_if(&q1); // [port, K3-5, I]
                        // [port, K7-2] the paths as learnt (a publication that finished has none)
                        let rk = peer_rank(source);
                        let aw = crate::ports::kad::query::takes(q0, rk);
                        if query.peers.peer_iter == q1.peers.peer_iter {
                            lemma_learnt_transfer(q0, q0, q1, *query, rk, Set::empty(), aw);
                        } else {
                            q0.lemma_cands_lookup();
                            query.lemma_cands_lookup();
                            assert(!q0.looks_up());
                        }
                    }
                }
                proof { // [port, K3-5, I] the query after the echo keeps its iterator views
                    let p0 = b0.queries; let p1 = self.queries;
                    if p0.pool().contains_key(query_id) {
                        let q0 = p0.pool()[query_id]; let q1 = p1.pool()[query_id];
                        assert(p1.pool() == p0.pool().insert(query_id, q1));
                        assert(q1.wf());
                        assert(q1.spec_id() == q0.spec_id());
                        assert(q1.looks_up() == q0.looks_up() && q1.members() == q0.members());
                        assert(q1.spec_target() == q0.spec_target() && q1.spec_num_results() == q0.spec_num_results());
                        assert(q1.emitted() == q0.emitted());
                    }
                }
                // [port, K3-5, I] one segment: `RecvResponse` (an acknowledgement), or none
                proof { assert(ev == ev0); } // [A17b, KG2] the host's premise of this event, at the node's view at entry
                self.log_put_response(Ghost(tok), Ghost(b0), Ghost(query_id), Ghost(source), Ghost(body), Ghost(ph));
            }
        };
        proof { crate::ports::kad::surface::inputs::lemma_rx_step(self.gid(), tok, old(self).recvd_of(), self.recvd_of(), old(self).log_of(), self.log_of()); } // [8.6]
    }

    /// [port, K3-4b, T13-shell] `NetworkBehaviour::on_swarm_event`'s body: the swarm's connection events (coupling.md §12).
    #[verifier::spinoff_prover] // [port, K3-4b] a separate solver
    fn on_swarm_event_k3(&mut self, event: FromSwarm)
        requires old(self).inv(), swarm_premise(&event), // [port, K3-4b] contract; [A17] KG2: the host's premise of the event
        ensures self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            // [A24, KIO] no I/O: both records as they were
            crate::protocol::ghost_log_io::sent_same(old(self).sent_of(), self.sent_of()),
            crate::protocol::ghost_log_io::recvd_same(old(self).recvd_of(), self.recvd_of()),
    {
        let ghost b0 = *self; // [port, K3-4b, I]
        self.listen_addresses.on_swarm_event(&event);
        let external_addresses_changed = self.external_addresses.on_swarm_event(&event);
        proof { assert(self.node_view() == b0.node_view()); } // [port, K3-4b] the address sets are not in the view

        if self.auto_mode && external_addresses_changed {
            self.determine_mode_from_external_addresses();
            proof { lemma_queue_extend(b0.queued_events@, self.queued_events@, self.gid(), b0.glog@@, self.glog@@); } // [outputs]
        }

        match event {
            FromSwarm::ConnectionEstablished(connection_established) => {
                self.on_connection_established(connection_established)
            }
            FromSwarm::ConnectionClosed(connection_closed) => {
                self.on_connection_closed(connection_closed)
            }
            FromSwarm::DialFailure(dial_failure) => self.on_dial_failure(dial_failure),
            FromSwarm::AddressChange(address_change) => self.on_address_change(address_change),
            // [port, K3-4b, T3] the arm's guard `if self.connected_peers.is_empty()` -> an `if` inside the arm (the
            // remaining arm does nothing; a guard that calls a method of `self` loses the postcondition in this Verus)
            FromSwarm::NewListenAddr(_) => {
                if self.connected_peers.is_empty() {
                    // A new listen addr was just discovered and we have no connected peers,
                    // it can mean that our network interfaces were not up but they are now
                    // so it might be a good idea to trigger a bootstrap.
                    let ghost b1 = *self; // [port, K3-4b, I]
                    let ghost st0 = self.bootstrap_status; // [port, K7-1]
                    self.bootstrap_status.trigger();
                    proof { lemma_boot_ok(self.queries, st0, self.queries, self.bootstrap_status); } // [port, K7-1]
                    proof { assert(self.node_view() == b1.node_view()); } // [port, K3-4b] the bootstrap is not in the view (KG22)
                }
            }
            _ => {}
        }
    }

    /// [port, K3-9, T13-shell] `NetworkBehaviour::handle_pending_outbound_connection`'s body: the addresses to dial a peer
    /// at (the transport's, KG20). Its routing-table lookup applies the bucket's pending candidate, which is logged
    /// (`log_lookup`, no change to the entry); the address books are only read.
    #[verifier::spinoff_prover] // [port, K3-9] a separate solver
    fn handle_pending_outbound_connection_k3(&mut self, maybe_peer: Option<PeerId>) -> (r: Result<Vec<Multiaddr>, ConnectionDenied>)
        requires old(self).inv(), // [port, K3-9] contract
        ensures self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            self.gsent == old(self).gsent, self.grecvd == old(self).grecvd, // [A24, KIO] no I/O: both records as they were
    {
        let Some(peer_id) = maybe_peer else {
            return Ok(vec![]);
        };

        let key = kbucket::Key::from(peer_id);
        self.catch_up(); // [port, K3-9, I]
        let ghost log0 = self.glog@@;
        let ghost t0 = self.kbuckets;
        let ghost v0 = self.node_view();
        let ghost man0 = self.gmanual();
        proof { reveal(table_inv); }
        // [port, K3-9, T3] `if let Some(kbucket::Entry::Present(mut entry, _)) = self.kbuckets.entry(&key) { .. } else
        // { Vec::new() }` -> a match whose other arms give the empty vector; the lookup's maintenance is logged
        let mut peer_addrs = match self.kbuckets.entry(&key) {
            Some(e) => {
                let ghost i = crate::protocol::Kademlia::types::bucket_of(t0.local_rank(), kbucket::key_rank(key));
                let ghost mid = e.lent();
                let a = match e {
                    kbucket::Entry::Present(mut entry, _) => {
                        let ghost b0 = *entry.0.bucket; // [port, K3-9, I]
                        // [port, K3-9, T9-call] `entry.value().iter().cloned().collect::<Vec<_>>()` -> `addrs_vec_k3`
                        let addrs = addrs_vec_k3(entry.value());
                        // [port, K3-9, T9-call] `debug_assert!(..)` -> `debug_assert_k3`
                        crate::ports::kad::shims::std_specs::debug_assert_k3(!addrs.is_empty());
                        proof { entry.0.bucket.lemma_keeps_keys(&b0); }
                        addrs
                    }
                    _ => Vec::new(),
                };
                let ghost fin = self.kbuckets.bucket_view(i as int);
                proof {
                    reveal(table_inv);
                    crate::ports::kad::table_log::lemma_with_bucket(gl::replay(self.gid(), log0), i, mid.view_b());
                    assert(kbucket::placed(fin, self.gid(), i));
                }
                self.log_lookup(Ghost(log0), Ghost(t0), Ghost(v0), Ghost(i), Ghost(mid.view_b()), Ghost(mid.spec_gnow()),
                    Ghost(fin), Ghost(man0), Ghost(snode::Step::RemoveEntry { peer: kbucket::key_rank(key) }));
                a
            }
            None => Vec::new(),
        };

        // [port, K3-9, T3] `for query in self.queries.iter()` -> a loop over the pool's identifiers with `get`
        let ids = self.queries.ids_k3();
        let mut k: usize = 0;
        while k < ids.len()
            invariant 0 <= k <= ids@.len(),
            decreases ids@.len() - k,
        {
            if let Some(query) = self.queries.get(&ids[k]) {
                if let Some(addrs) = query.peers.addresses.get(&peer_id) {
                    extend_addrs_k3(&mut peer_addrs, addrs) // [port, K3-9, T9-call] `peer_addrs.extend(addrs.iter().cloned())`
                }
            }
            k += 1;
        }

        Ok(peer_addrs)
    }

    /// [port, K3-4b, I] Restores the invariant after the pool changed query `qid` in its address book only (the
    /// transport's, D9): nothing the spec sees changed. Ghost state only.
    fn log_addresses(&mut self, Ghost(b0): Ghost<Self>, Ghost(qid): Ghost<QueryId>)
        requires
            b0.inv(),
            *old(self) == (Behaviour { queries: old(self).queries, ..b0 }),
            old(self).queries.spec_config() == b0.queries.spec_config(),
            old(self).queries.spec_next_id() == b0.queries.spec_next_id(),
            !b0.queries.pool().contains_key(qid) ==> old(self).queries.pool() == b0.queries.pool(),
            b0.queries.pool().contains_key(qid) ==> old(self).queries.pool() == b0.queries.pool().insert(qid, old(self).queries.pool()[qid])
                && old(self).queries.pool()[qid].peers.peer_iter == b0.queries.pool()[qid].peers.peer_iter
                && old(self).queries.pool()[qid].info == b0.queries.pool()[qid].info
                && old(self).queries.pool()[qid].id == b0.queries.pool()[qid].id
                && old(self).queries.pool()[qid].phase == b0.queries.pool()[qid].phase, // [fix, KAD-02]
        ensures
            self.gsent == old(self).gsent, self.grecvd == old(self).grecvd, // [A24, KIO] no I/O: both records as they were
            self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            *self == *old(self),
    {
        proof { lemma_boot_ok(b0.queries, b0.bootstrap_status, old(self).queries, old(self).bootstrap_status); } // [port, K7-1]
        proof {
            let p0 = b0.queries;
            let p1 = self.queries;
            if p0.pool().contains_key(qid) {
                reveal(query_inv);
                p0.lemma_wf_ids();
                QueryPool::lemma_views_frame(p1.pool()[qid], p0.pool()[qid]);
                lemma_pool_pq_ok(p0, b0.gqueries_of(), b0.gcfg@, qid);
                lemma_paths_ready_frame(p0.pool()[qid], p1.pool()[qid]); // [port, K7-2]
                lemma_pool_updated(p0, p1, qid, b0.gqueries_of(), b0.gcfg@);
                lemma_view_frame(p0.pool()[qid], p1.pool()[qid], b0.gqueries_of()[qid.idx()]);
                assert(query_view(p1.pool()[qid], b0.gqueries_of()[qid.idx()]) == query_view(p0.pool()[qid], b0.gqueries_of()[qid.idx()]));
                reveal(query_inv);
                assert(queries_view(p1, b0.gqueries_of()) =~= queries_view(p0, b0.gqueries_of()));
            } else {
                lemma_pool_same(p0, p1, b0.gqueries_of(), b0.gcfg@);
            }
            assert forall|q: QueryId| #[trigger] p1.pool().contains_key(q) implies p0.pool().contains_key(q)
                && p1.pool()[q].spec_info() == p0.pool()[q].spec_info() && p1.pool()[q].emitted() == p0.pool()[q].emitted()
                && shrinks(p0.pool()[q], p1.pool()[q]) by {
                if q == qid { QueryPool::lemma_views_frame(p1.pool()[qid], p0.pool()[qid]); }
            }
            lemma_puts_frame(p0, p1, b0.gpending(), b0.gpending(), b0.gissued());
            lemma_waits(p0, p1, b0.gpending(), b0.gpending());
            lemma_announce_frame(p0, p1, self.local_peer_id);
            assert(self.node_view() == b0.node_view());
        }
    }

    #[verifier::spinoff_prover] // [port, K3-4b] a separate solver
    fn address_failed(&mut self, peer_id: PeerId, address: &Multiaddr)
        requires old(self).inv(), // [port, K3-4b] contract
        ensures self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            self.gsent == old(self).gsent, self.grecvd == old(self).grecvd, // [A24, KIO] no I/O: both records as they were
    {
        let key = kbucket::Key::from(peer_id);
        self.catch_up(); // [port, K3-4b, I]
        let ghost log0 = self.glog@@;
        let ghost t0 = self.kbuckets;
        let ghost v0 = self.node_view();
        let ghost man0 = self.gmanual();
        proof { reveal(table_inv); }

        // [port, K3-4b, T3] `if let Some(addrs) = self.kbuckets.entry(&key).as_mut().and_then(|e| e.value())` -> a match on
        // the entry, the body once for each kind of entry that has a value; the lookup's maintenance is logged
        if let Some(e) = self.kbuckets.entry(&key) {
            let ghost i = crate::protocol::Kademlia::types::bucket_of(t0.local_rank(), kbucket::key_rank(key));
            let ghost mid = e.lent();
            match e {
                kbucket::Entry::Present(mut entry, _) => {
                    let ghost b0 = *entry.0.bucket; // [port, K3-4b, I]
                    let addrs = entry.value();
                    // TODO: Ideally, the address should only be removed if the error can
                    // be classified as "permanent" but since `err` is currently a borrowed
                    // trait object without a `'static` bound, even downcasting for inspection
                    // of the error is not possible (and also not truly desirable or ergonomic).
                    // The error passed in should rather be a dedicated enum.
                    if addrs.remove(address).is_ok() {
                        crate::ports::kad::shims::tracing::debug!(
                            peer=%peer_id,
                            %address,
                            "Address removed from peer due to error."
                        );
                    } else {
                        // Despite apparently having no reachable address (any longer),
                        // the peer is kept in the routing table with the last address to avoid
                        // (temporary) loss of network connectivity to "flush" the routing
                        // table. Once in, a peer is only removed from the routing table
                        // if it is the least recently connected peer, currently disconnected
                        // and is unreachable in the context of another peer pending insertion
                        // into the same bucket. This is handled transparently by the
                        // `KBucketsTable` and takes effect through `KBucketsTable::take_applied_pending`
                        // within `Behaviour::poll`.
                        crate::ports::kad::shims::tracing::debug!(
                            peer=%peer_id,
                            %address,
                            "Last remaining address of peer is unreachable."
                        );
                    }
                    proof { entry.0.bucket.lemma_keeps_keys(&b0); }
                }
                kbucket::Entry::Pending(mut entry, _) => {
                    let ghost b0 = *entry.0.bucket; // [port, K3-4b, I]
                    let addrs = entry.value();
                    if addrs.remove(address).is_ok() {
                        crate::ports::kad::shims::tracing::debug!(
                            peer=%peer_id,
                            %address,
                            "Address removed from peer due to error."
                        );
                    } else {
                        crate::ports::kad::shims::tracing::debug!(
                            peer=%peer_id,
                            %address,
                            "Last remaining address of peer is unreachable."
                        );
                    }
                    proof { entry.0.bucket.lemma_keeps_keys(&b0); }
                }
                kbucket::Entry::Absent(..) => {}
            }
            let ghost fin = self.kbuckets.bucket_view(i as int);
            proof {
                reveal(table_inv);
                crate::ports::kad::table_log::lemma_with_bucket(gl::replay(self.gid(), log0), i, mid.view_b());
                assert(kbucket::placed(fin, self.gid(), i));
            }
            self.log_lookup(Ghost(log0), Ghost(t0), Ghost(v0), Ghost(i), Ghost(mid.view_b()), Ghost(mid.spec_gnow()),
                Ghost(fin), Ghost(man0), Ghost(snode::Step::RemoveEntry { peer: kbucket::key_rank(key) }));
        }

        // [port, K3-4b, T3] `for query in self.queries.iter_mut()` -> a loop over the pool's identifiers with `get_mut`
        let ids = self.queries.ids_k3();
        let mut k: usize = 0;
        while k < ids.len()
            invariant self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), 0 <= k <= ids@.len(),
                self.gsent == old(self).gsent, self.grecvd == old(self).grecvd, // [A24, KIO] no I/O in the loop
            decreases ids@.len() - k,
        {
            let ghost bk = *self; // [port, K3-4b, I]
            if let Some(query) = self.queries.get_mut(&ids[k]) {
                if let Some(addrs) = query.peers.addresses.get_mut(&peer_id) {
                    retain_ne_k3(addrs, address); // [port, K3-4b, T9-call] `addrs.retain(|a| a != address)`
                }
            }
            self.log_addresses(Ghost(bk), Ghost(ids@[k as int])); // [port, K3-4b, I]
            k += 1;
        }
    }

    #[verifier::spinoff_prover] // [port, K3-4b] a separate solver
    fn on_connection_established(
        &mut self,
        ev: ConnectionEstablished,
    )
        requires old(self).inv(), // [port, K3-4b] contract
        ensures self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            self.gsent == old(self).gsent, self.grecvd == old(self).grecvd, // [A24, KIO] no I/O: both records as they were
    {
        // [port, K3-4b, T3] the parameter's pattern -> a `let` (Verus takes plain identifiers as parameters)
        let ConnectionEstablished {
            peer_id,
            failed_addresses,
            other_established,
            ..
        } = ev;
        // [port, K3-4b, T3] `for addr in failed_addresses` -> an index loop
        let mut j: usize = 0;
        while j < failed_addresses.len()
            invariant self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), 0 <= j <= failed_addresses@.len(),
                self.gsent == old(self).gsent, self.grecvd == old(self).grecvd, // [A24, KIO] no I/O in the loop
            decreases failed_addresses@.len() - j,
        {
            let addr = &failed_addresses[j];
            self.address_failed(peer_id, addr);
            j += 1;
        }

        // Peer's first connection.
        if other_established == 0 {
            self.connected_peers.insert(peer_id);
        }
    }

    #[verifier::spinoff_prover] // [port, K3-4b] a separate solver
    fn on_address_change(
        &mut self,
        ev: AddressChange,
    )
        requires old(self).inv(), // [port, K3-4b] contract
        ensures self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            self.gsent == old(self).gsent, self.grecvd == old(self).grecvd, // [A24, KIO] no I/O: both records as they were
    {
        let ghost log_in = self.log_of(); // [H] the log at entry (`old` is shadowed by the event's field below)
        let ghost gs_in = self.gsent; // [A24, KIO] the records at entry
        let ghost gr_in = self.grecvd;
        // [port, K3-4b, T3] the parameter's pattern -> a `let` (Verus takes plain identifiers as parameters)
        let AddressChange {
            peer_id: peer,
            old,
            new,
            ..
        } = ev;
        let (old, new) = (old.get_remote_address(), new.get_remote_address());

        let key = kbucket::Key::from(peer); // [port, K3-4b, I] the entry's key, bound for the log
        self.catch_up(); // [port, K3-4b, I]
        let ghost log0 = self.glog@@;
        let ghost t0 = self.kbuckets;
        let ghost v0 = self.node_view();
        let ghost man0 = self.gmanual();
        proof { reveal(table_inv); }
        // Update routing table.
        // [port, K3-4b, T3] `if let Some(addrs) = self.kbuckets.entry(&kbucket::Key::from(peer)).as_mut().and_then(|e|
        // e.value()) { .. } else { .. }` -> a match on the entry, the body once for each kind of entry that has a value
        match self.kbuckets.entry(&key) {
            Some(e) => {
                let ghost i = crate::protocol::Kademlia::types::bucket_of(t0.local_rank(), kbucket::key_rank(key));
                let ghost mid = e.lent();
                match e {
                    kbucket::Entry::Present(mut entry, _) => {
                        let ghost b0 = *entry.0.bucket; // [port, K3-4b, I]
                        let addrs = entry.value();
                        if addrs.replace(old, new) {
                            crate::ports::kad::shims::tracing::debug!(
                                %peer,
                                old_address=%old,
                                new_address=%new,
                                "Old address replaced with new address for peer."
                            );
                        } else {
                            crate::ports::kad::shims::tracing::debug!(
                                %peer,
                                old_address=%old,
                                new_address=%new,
                                "Old address not replaced with new address for peer as old address wasn't present.",
                            );
                        }
                        proof { entry.0.bucket.lemma_keeps_keys(&b0); }
                    }
                    kbucket::Entry::Pending(mut entry, _) => {
                        let ghost b0 = *entry.0.bucket; // [port, K3-4b, I]
                        let addrs = entry.value();
                        if addrs.replace(old, new) {
                            crate::ports::kad::shims::tracing::debug!(
                                %peer,
                                old_address=%old,
                                new_address=%new,
                                "Old address replaced with new address for peer."
                            );
                        } else {
                            crate::ports::kad::shims::tracing::debug!(
                                %peer,
                                old_address=%old,
                                new_address=%new,
                                "Old address not replaced with new address for peer as old address wasn't present.",
                            );
                        }
                        proof { entry.0.bucket.lemma_keeps_keys(&b0); }
                    }
                    kbucket::Entry::Absent(..) => {
                        crate::ports::kad::shims::tracing::debug!(
                            %peer,
                            old_address=%old,
                            new_address=%new,
                            "Old address not replaced with new address for peer as peer is not present in the \
                             routing table."
                        );
                    }
                }
                let ghost fin = self.kbuckets.bucket_view(i as int);
                proof {
                    reveal(table_inv);
                    crate::ports::kad::table_log::lemma_with_bucket(gl::replay(self.gid(), log0), i, mid.view_b());
                    assert(kbucket::placed(fin, self.gid(), i));
                }
                self.log_lookup(Ghost(log0), Ghost(t0), Ghost(v0), Ghost(i), Ghost(mid.view_b()), Ghost(mid.spec_gnow()),
                    Ghost(fin), Ghost(man0), Ghost(snode::Step::RemoveEntry { peer: kbucket::key_rank(key) }));
            }
            None => {
                crate::ports::kad::shims::tracing::debug!(
                    %peer,
                    old_address=%old,
                    new_address=%new,
                    "Old address not replaced with new address for peer as peer is not present in the \
                     routing table."
                );
            }
        }

        // Update query address cache.
        //
        // Given two connected nodes: local node A and remote node B. Say node B
        // is not in node A's routing table. Additionally node B is part of the
        // `Query::addresses` list of an ongoing query on node A. Say Node
        // B triggers an address change and then disconnects. Later on the
        // earlier mentioned query on node A would like to connect to node B.
        // Without replacing the address in the `Query::addresses` set node
        // A would attempt to dial the old and not the new address.
        //
        // While upholding correctness, iterating through all discovered
        // addresses of a peer in all currently ongoing queries might have a
        // large performance impact. If so, the code below might be worth
        // revisiting.
        // [port, K3-4b, T3] `for query in self.queries.iter_mut()` -> a loop over the pool's identifiers with `get_mut`
        let ids = self.queries.ids_k3();
        let mut k: usize = 0;
        while k < ids.len()
            invariant self.inv(), gl::log_grows(log_in, self.log_of()), 0 <= k <= ids@.len(),
                self.gsent == gs_in && self.grecvd == gr_in, // [A24, KIO] no I/O in the loop
            decreases ids@.len() - k,
        {
            let ghost bk = *self; // [port, K3-4b, I]
            if let Some(query) = self.queries.get_mut(&ids[k]) {
                if let Some(addrs) = query.peers.addresses.get_mut(&peer) {
                    // [port, K3-4b, T9-call] `for addr in addrs.iter_mut() { if addr == old { *addr = new.clone(); } }`
                    replace_eq_k3(addrs, old, new);
                }
            }
            self.log_addresses(Ghost(bk), Ghost(ids@[k as int])); // [port, K3-4b, I]
            k += 1;
        }
    }

    #[verifier::spinoff_prover] // [port, K3-4b] a separate solver
    fn on_dial_failure(&mut self, ev: DialFailure)
        requires old(self).inv(), dial_premise(&ev), // [port, K3-4b] contract; [A17] KG2: the host's premise of the event
        ensures self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            // [A24, KIO] no I/O: both records as they were
            crate::protocol::ghost_log_io::sent_same(old(self).sent_of(), self.sent_of()),
            crate::protocol::ghost_log_io::recvd_same(old(self).recvd_of(), self.recvd_of()),
    {
        // [port, K3-4b, T3] the parameter's pattern -> a `let` (Verus takes plain identifiers as parameters)
        let DialFailure { peer_id, error, .. } = ev;
        let Some(peer_id) = peer_id else { return };

        match error {
            DialError::LocalPeerId { .. }
            | DialError::WrongPeerId { .. }
            | DialError::Aborted
            | DialError::Denied { .. }
            | DialError::Transport(_)
            | DialError::NoAddresses => {
                if let DialError::Transport(addresses) = error {
                    // [port, K3-4b, T3] `for (addr, _) in addresses` -> an index loop
                    let mut j: usize = 0;
                    while j < addresses.len()
                        invariant self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), 0 <= j <= addresses@.len(),
                            self.gsent == old(self).gsent, self.grecvd == old(self).grecvd, // [A24, KIO] no I/O in the loop
                        decreases addresses@.len() - j,
                    {
                        let (addr, _) = &addresses[j];
                        self.address_failed(peer_id, addr);
                        j += 1;
                    }
                }

                // [port, K3-4b, T3] `for query in self.queries.iter_mut()` -> a loop over the pool's identifiers with `get_mut`;
                // each lookup that waited for the peer logs `RequestFailed` (`log_request_failed`)
                let ids = self.queries.ids_k3();
                let mut k: usize = 0;
                while k < ids.len()
                    invariant self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), 0 <= k <= ids@.len(),
                        self.gsent == old(self).gsent, self.grecvd == old(self).grecvd, // [A24, KIO] no I/O in the loop
                    decreases ids@.len() - k,
                {
                    let ghost bk = *self; // [port, K3-4b, I]
                    proof { lemma_query_cfg(self.queries, self.gqueries_of(), self.gcfg@); self.queries.lemma_wf_ids(); }
                    if let Some(query) = self.queries.get_mut(&ids[k]) {
                        let ghost q0 = *query; // [port, K7-2, I]
                        query.on_failure(&peer_id);
                        proof { lemma_failure_paths(q0, *query, peer_rank(peer_id)); }
                    }
                    self.log_request_failed(Ghost(bk), Ghost(ids@[k as int]), Ghost(peer_id)); // [port, K3-4b, I]
                    k += 1;
                }
            }
            DialError::DialPeerConditionFalse(
                dial_opts::PeerCondition::Disconnected
                | dial_opts::PeerCondition::NotDialing
                | dial_opts::PeerCondition::DisconnectedAndNotDialing,
            ) => {
                // We might (still) be connected, or about to be connected, thus do not report the
                // failure to the queries.
            }
            DialError::DialPeerConditionFalse(dial_opts::PeerCondition::Always) => {
                // [port, K3-4b, KG2] the behaviour dials only with the default condition (`DisconnectedAndNotDialing`): the
                // host's premise of the event (`dial_premise`, `surface/scope.rs`; it was an unconditional axiom), so this arm is unreachable
                // [port, K3-4b, T9-call] `unreachable!(..)` -> `abort`
                crate::ports::kad::shims::std_specs::abort("DialPeerCondition::Always can not trigger DialPeerConditionFalse.");
            }
        }
    }

    #[verifier::spinoff_prover] // [port, K3-4b] a separate solver
    fn on_connection_closed(
        &mut self,
        ev: ConnectionClosed,
    )
        requires old(self).inv(), // [port, K3-4b] contract
        ensures self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), // [H] the log only grows
            self.gsent == old(self).gsent, self.grecvd == old(self).grecvd, // [A24, KIO] no I/O: both records as they were
    {
        // [port, K3-4b, T3] the parameter's pattern -> a `let` (Verus takes plain identifiers as parameters)
        let ConnectionClosed {
            peer_id,
            remaining_established,
            connection_id,
            ..
        } = ev;
        self.connections.remove(&connection_id);

        if remaining_established == 0 {
            // [port, K3-4b, T3] `for query in self.queries.iter_mut()` -> a loop over the pool's identifiers with `get_mut`;
            // each lookup that waited for the peer logs `RequestFailed` (`log_request_failed`)
            let ids = self.queries.ids_k3();
            let mut k: usize = 0;
            while k < ids.len()
                invariant self.inv(), gl::log_grows(old(self).log_of(), self.log_of()), 0 <= k <= ids@.len(),
                    self.gsent == old(self).gsent, self.grecvd == old(self).grecvd, // [A24, KIO] no I/O in the loop
                decreases ids@.len() - k,
            {
                let ghost bk = *self; // [port, K3-4b, I]
                proof { lemma_query_cfg(self.queries, self.gqueries_of(), self.gcfg@); self.queries.lemma_wf_ids(); }
                if let Some(query) = self.queries.get_mut(&ids[k]) {
                    let ghost q0 = *query; // [port, K7-2, I]
                    query.on_failure(&peer_id);
                    proof { lemma_failure_paths(q0, *query, peer_rank(peer_id)); }
                }
                self.log_request_failed(Ghost(bk), Ghost(ids@[k as int]), Ghost(peer_id)); // [port, K3-4b, I]
                k += 1;
            }
            self.connection_updated(peer_id, None, NodeStatus::Disconnected);
            self.connected_peers.remove(&peer_id);
        }
    }

    /// Preloads a new [`Handler`] with requests that are waiting
    /// to be sent to the newly connected peer.
    #[verifier::external] // [port, K2] not yet verified
    fn preload_new_handler(
        &mut self,
        handler: &mut Handler,
        connection_id: ConnectionId,
        peer: PeerId,
    ) {
        self.connections.insert(connection_id, peer);
        // Queue events for sending pending RPCs to the connected peer.
        // There can be only one pending RPC for a particular peer and query per definition.
        for (_peer_id, event) in self.queries.iter_mut().filter_map(|q| {
            q.pending_rpcs
                .iter()
                .position(|(p, _)| p == &peer)
                .map(|p| q.pending_rpcs.remove(p))
        }) {
            handler.on_behaviour_event(event)
        }
    }
}
} // verus! [port, K2]

verus! { // [port, K2]
/// Exponentially decrease the given duration (base 2).
fn exp_decrease(ttl: Duration, exp: u32) -> (r: Duration)
    ensures bounded_dur(ttl) ==> bounded_dur(r), // [port, K2] contract: never longer than `ttl`
{
    // [port, K2] vstd's `checked_shr` returns `x >> exp`; a right shift never grows the value
    proof { assert(forall|x: u64, n: u32| n < 64 ==> #[trigger] (x >> n) <= x) by (bit_vector); }
    Duration::from_secs(ttl.as_secs().checked_shr(exp).unwrap_or(0))
}
} // verus! [port, K2]

impl<TStore> NetworkBehaviour for Behaviour<TStore>
where
    TStore: RecordStore + Send + 'static,
{
    type ConnectionHandler = Handler;
    type ToSwarm = Event;

    fn handle_established_inbound_connection(
        &mut self,
        connection_id: ConnectionId,
        peer: PeerId,
        local_addr: &Multiaddr,
        remote_addr: &Multiaddr,
    ) -> Result<THandler<Self>, ConnectionDenied> {
        let connected_point = ConnectedPoint::Listener {
            local_addr: local_addr.clone(),
            send_back_addr: remote_addr.clone(),
        };

        let mut handler = Handler::new(
            self.protocol_config.clone(),
            connected_point,
            peer,
            self.mode,
        );
        self.preload_new_handler(&mut handler, connection_id, peer);

        Ok(handler)
    }

    fn handle_established_outbound_connection(
        &mut self,
        connection_id: ConnectionId,
        peer: PeerId,
        addr: &Multiaddr,
        role_override: Endpoint,
        port_use: PortUse,
    ) -> Result<THandler<Self>, ConnectionDenied> {
        let connected_point = ConnectedPoint::Dialer {
            address: addr.clone(),
            role_override,
            port_use,
        };

        let mut handler = Handler::new(
            self.protocol_config.clone(),
            connected_point,
            peer,
            self.mode,
        );
        self.preload_new_handler(&mut handler, connection_id, peer);

        Ok(handler)
    }

    fn handle_pending_outbound_connection(
        &mut self,
        _connection_id: ConnectionId,
        maybe_peer: Option<PeerId>,
        _addresses: &[Multiaddr],
        _effective_role: Endpoint,
    ) -> Result<Vec<Multiaddr>, ConnectionDenied> {
        self.handle_pending_outbound_connection_k3(maybe_peer) // [port, K3-9, T13-shell] the body, in `verus!`
    }

    fn on_connection_handler_event(
        &mut self,
        source: PeerId,
        connection: ConnectionId,
        event: THandlerOutEvent<Self>,
    ) {
        self.on_connection_handler_event_k3(source, connection, event) // [port, K3-5, T13-shell] the body, in `verus!`
    }

    fn poll(
        &mut self,
        cx: &mut Context<'_>,
    ) -> Poll<ToSwarm<Self::ToSwarm, THandlerInEvent<Self>>> {
        self.poll_k3(cx) // [port, K3, T13-shell] the body is `poll_k3`, in `verus!`
    }
    fn on_swarm_event(&mut self, event: FromSwarm) {
        self.on_swarm_event_k3(event) // [port, K3-4b, T13-shell] the body is `on_swarm_event_k3`, in `verus!`
    }
}

verus! { // [port, K2] the events and results
/// Peer Info combines a Peer ID with a set of multiaddrs that the peer is listening on.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PeerInfo {
    pub peer_id: PeerId,
    pub addrs: Vec<Multiaddr>,
}

/// A quorum w.r.t. the configured replication factor specifies the minimum
/// number of distinct nodes that must be successfully contacted in order
/// for a query to succeed.
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum Quorum {
    One,
    Majority,
    All,
    N(NonZeroUsize),
}

impl Quorum {
    /// Evaluate the quorum w.r.t a given total (number of peers).
    fn eval(&self, total: NonZeroUsize) -> (r: NonZeroUsize)
        ensures 1 <= r.get() <= total.get(), // [port, K3] contract
    {
        proof { vstd::std_specs::nonzero::axiom_nonzero_is_not_zero(total); }
        match self {
            Quorum::One => NonZeroUsize::new(1).expect("1 != 0"),
            Quorum::Majority => NonZeroUsize::new(total.get() / 2 + 1).expect("n + 1 != 0"),
            Quorum::All => total,
            // [port, K3, T9-call] `NonZeroUsize::min(total, *n)` -> `nonzero_min(total, *n)` (vstd specifies no `Ord` for
            // `NonZero`)
            Quorum::N(n) => crate::ports::kad::shims::std_specs::nonzero_min(total, *n),
        }
    }
}

/// A record either received by the given peer or retrieved from the local
/// record store.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PeerRecord {
    /// The peer from whom the record was received. `None` if the record was
    /// retrieved from local storage.
    pub peer: Option<PeerId>,
    pub record: Record,
}

//////////////////////////////////////////////////////////////////////////////
// Events

/// The events produced by the `Kademlia` behaviour.
///
/// See [`NetworkBehaviour::poll`].
#[derive(Debug, Clone)]
#[verifier::external_derive(Clone)] // [port, K2] the derived clone copies a tuple, which Verus does not model
#[allow(clippy::large_enum_variant)]
pub enum Event {
    /// An inbound request has been received and handled.
    // Note on the difference between 'request' and 'query': A request is a
    // single request-response style exchange with a single remote peer. A query
    // is made of multiple requests across multiple remote peers.
    InboundRequest { request: InboundRequest },

    /// An outbound query has made progress.
    OutboundQueryProgressed {
        /// The ID of the query that finished.
        id: QueryId,
        /// The intermediate result of the query.
        result: QueryResult,
        /// Execution statistics from the query.
        stats: QueryStats,
        /// Indicates which event this is, if there are multiple responses for a single query.
        step: ProgressStep,
    },

    /// The routing table has been updated with a new peer and / or
    /// address, thereby possibly evicting another peer.
    RoutingUpdated {
        /// The ID of the peer that was added or updated.
        peer: PeerId,
        /// Whether this is a new peer and was thus just added to the routing
        /// table, or whether it is an existing peer who's addresses changed.
        is_new_peer: bool,
        /// The full list of known addresses of `peer`.
        addresses: Addresses,
        /// Returns the minimum inclusive and maximum inclusive distance for
        /// the bucket of the peer.
        bucket_range: (Distance, Distance),
        /// The ID of the peer that was evicted from the routing table to make
        /// room for the new peer, if any.
        old_peer: Option<PeerId>,
    },

    /// A peer has connected for whom no listen address is known.
    ///
    /// If the peer is to be added to the routing table, a known
    /// listen address for the peer must be provided via [`Behaviour::add_address`].
    UnroutablePeer { peer: PeerId },

    /// A connection to a peer has been established for whom a listen address
    /// is known but the peer has not been added to the routing table either
    /// because [`BucketInserts::Manual`] is configured or because
    /// the corresponding bucket is full.
    ///
    /// If the peer is to be included in the routing table, it must
    /// must be explicitly added via [`Behaviour::add_address`], possibly after
    /// removing another peer.
    ///
    /// See [`Behaviour::kbucket`] for insight into the contents of
    /// the k-bucket of `peer`.
    RoutablePeer { peer: PeerId, address: Multiaddr },

    /// A connection to a peer has been established for whom a listen address
    /// is known but the peer is only pending insertion into the routing table
    /// if the least-recently disconnected peer is unresponsive, i.e. the peer
    /// may not make it into the routing table.
    ///
    /// If the peer is to be unconditionally included in the routing table,
    /// it should be explicitly added via [`Behaviour::add_address`] after
    /// removing another peer.
    ///
    /// See [`Behaviour::kbucket`] for insight into the contents of
    /// the k-bucket of `peer`.
    PendingRoutablePeer { peer: PeerId, address: Multiaddr },

    /// This peer's mode has been updated automatically.
    ///
    /// This happens in response to an external
    /// address being added or removed.
    ModeChanged { new_mode: Mode },
}

/// Information about progress events.
#[derive(Clone, Copy, Debug)]
pub struct ProgressStep {
    /// The index into the event
    pub count: NonZeroUsize,
    /// Is this the final event?
    pub last: bool,
}


impl ProgressStep {
    fn first() -> (r: Self)
        ensures r.count.get() == 1, !r.last, // [port, K3] contract
    {
        Self {
            count: NonZeroUsize::new(1).expect("1 to be greater than 0."),
            last: false,
        }
    }

    fn first_and_last() -> (r: Self)
        ensures r.count.get() == 1, r.last, // [port, K3] contract
    {
        let mut first = ProgressStep::first();
        first.last = true;
        first
    }

    fn next(&self) -> (r: Self)
        requires !self.last, // [port, K3] contract
        ensures r.count.get() == self.count.get() + 1, !r.last,
    {
        // [port, K3] `assert!(!self.last)` -> `abort` (requires false)
        if self.last { crate::ports::kad::shims::std_specs::abort("assertion failed: !self.last"); }
        // [port, T-A17] `+ 1` aborts instead of wrapping (KG17 was a universal axiom)
        let count = NonZeroUsize::new(crate::ports::kad::shims::std_specs::checked_inc_usize(self.count.get())).expect("Adding 1 not to result in 0.");

        Self { count, last: false }
    }
}

/// Information about a received and handled inbound request.
#[derive(Debug, Clone)]
pub enum InboundRequest {
    /// Request for the list of nodes whose IDs are the closest to `key`.
    FindNode { num_closer_peers: usize },
    /// Same as `FindNode`, but should also return the entries of the local
    /// providers list for this key.
    GetProvider {
        num_closer_peers: usize,
        num_provider_peers: usize,
    },
    /// A peer sent an add provider request.
    /// If filtering [`StoreInserts::FilterBoth`] is enabled, the [`ProviderRecord`] is
    /// included.
    ///
    /// See [`StoreInserts`] and [`Config::set_record_filtering`] for details..
    AddProvider { record: Option<ProviderRecord> },
    /// Request to retrieve a record.
    GetRecord {
        num_closer_peers: usize,
        present_locally: bool,
    },
    /// A peer sent a put record request.
    /// If filtering [`StoreInserts::FilterBoth`] is enabled, the [`Record`] is included.
    ///
    /// See [`StoreInserts`] and [`Config::set_record_filtering`].
    PutRecord {
        source: PeerId,
        connection: ConnectionId,
        record: Option<Record>,
    },
}

/// The results of Kademlia queries.
#[derive(Debug, Clone)]
pub enum QueryResult {
    /// The result of [`Behaviour::bootstrap`].
    Bootstrap(BootstrapResult),

    /// The result of [`Behaviour::get_closest_peers`].
    GetClosestPeers(GetClosestPeersResult),

    /// The result of [`Behaviour::get_providers`].
    GetProviders(GetProvidersResult),

    /// The result of [`Behaviour::start_providing`].
    StartProviding(AddProviderResult),

    /// The result of a (automatic) republishing of a provider record.
    RepublishProvider(AddProviderResult),

    /// The result of [`Behaviour::get_record`].
    GetRecord(GetRecordResult),

    /// The result of [`Behaviour::put_record`].
    PutRecord(PutRecordResult),

    /// The result of a (automatic) republishing of a (value-)record.
    RepublishRecord(PutRecordResult),
}

/// The result of [`Behaviour::get_record`].
pub type GetRecordResult = Result<GetRecordOk, GetRecordError>;

/// The successful result of [`Behaviour::get_record`].
#[derive(Debug, Clone)]
#[allow(clippy::large_enum_variant)]
pub enum GetRecordOk {
    FoundRecord(PeerRecord),
    FinishedWithNoAdditionalRecord {
        /// If caching is enabled, these are the peers closest
        /// _to the record key_ (not the local node) that were queried but
        /// did not return the record, sorted by distance to the record key
        /// from closest to farthest. How many of these are tracked is configured
        /// by [`Config::set_caching`].
        ///
        /// Writing back the cache at these peers is a manual operation.
        /// ie. you may wish to use these candidates with [`Behaviour::put_record_to`]
        /// after selecting one of the returned records.
        cache_candidates: BTreeMap<kbucket::Distance, PeerId>,
    },
}

/// The error result of [`Behaviour::get_record`].
#[derive(Debug, Clone)]
pub enum GetRecordError {
    NotFound {
        key: record::Key,
        closest_peers: Vec<PeerId>,
    },
    Timeout { key: record::Key },
}

impl GetRecordError {
    /// Gets the key of the record for which the operation failed.
    pub fn key(&self) -> &record::Key {
        match self {
            GetRecordError::Timeout { key, .. } => key,
            GetRecordError::NotFound { key, .. } => key,
        }
    }

    /// Extracts the key of the record for which the operation failed,
    /// consuming the error.
    pub fn into_key(self) -> record::Key {
        match self {
            GetRecordError::Timeout { key, .. } => key,
            GetRecordError::NotFound { key, .. } => key,
        }
    }
}

/// The result of [`Behaviour::put_record`].
pub type PutRecordResult = Result<PutRecordOk, PutRecordError>;

/// The successful result of [`Behaviour::put_record`].
#[derive(Debug, Clone)]
pub struct PutRecordOk {
    pub key: record::Key,
}

/// The error result of [`Behaviour::put_record`].
#[derive(Debug, Clone)]
pub enum PutRecordError {
    QuorumFailed {
        key: record::Key,
        /// [`PeerId`]s of the peers the record was successfully stored on.
        success: Vec<PeerId>,
        quorum: NonZeroUsize,
    },
    Timeout {
        key: record::Key,
        /// [`PeerId`]s of the peers the record was successfully stored on.
        success: Vec<PeerId>,
        quorum: NonZeroUsize,
    },
}

impl PutRecordError {
    /// Gets the key of the record for which the operation failed.
    pub fn key(&self) -> &record::Key {
        match self {
            PutRecordError::QuorumFailed { key, .. } => key,
            PutRecordError::Timeout { key, .. } => key,
        }
    }

    /// Extracts the key of the record for which the operation failed,
    /// consuming the error.
    pub fn into_key(self) -> record::Key {
        match self {
            PutRecordError::QuorumFailed { key, .. } => key,
            PutRecordError::Timeout { key, .. } => key,
        }
    }
}

/// The result of [`Behaviour::bootstrap`].
pub type BootstrapResult = Result<BootstrapOk, BootstrapError>;

/// The successful result of [`Behaviour::bootstrap`].
#[derive(Debug, Clone)]
pub struct BootstrapOk {
    pub peer: PeerId,
    pub num_remaining: u32,
}

/// The error result of [`Behaviour::bootstrap`].
#[derive(Debug, Clone)]
pub enum BootstrapError {
    Timeout {
        peer: PeerId,
        num_remaining: Option<u32>,
    },
}

/// The result of [`Behaviour::get_closest_peers`].
pub type GetClosestPeersResult = Result<GetClosestPeersOk, GetClosestPeersError>;

/// The successful result of [`Behaviour::get_closest_peers`].
#[derive(Debug, Clone)]
pub struct GetClosestPeersOk {
    pub key: Vec<u8>,
    pub peers: Vec<PeerInfo>,
}

/// The error result of [`Behaviour::get_closest_peers`].
#[derive(Debug, Clone)]
pub enum GetClosestPeersError {
    Timeout { key: Vec<u8>, peers: Vec<PeerInfo> },
}

impl GetClosestPeersError {
    /// Gets the key for which the operation failed.
    pub fn key(&self) -> &Vec<u8> {
        match self {
            GetClosestPeersError::Timeout { key, .. } => key,
        }
    }

    /// Extracts the key for which the operation failed,
    /// consuming the error.
    pub fn into_key(self) -> Vec<u8> {
        match self {
            GetClosestPeersError::Timeout { key, .. } => key,
        }
    }
}

/// The result of [`Behaviour::get_providers`].
pub type GetProvidersResult = Result<GetProvidersOk, GetProvidersError>;

/// The successful result of [`Behaviour::get_providers`].
#[derive(Debug, Clone)]
pub enum GetProvidersOk {
    FoundProviders {
        key: record::Key,
        /// The new set of providers discovered.
        providers: HashSet<PeerId>,
    },
    FinishedWithNoAdditionalRecord {
        closest_peers: Vec<PeerId>,
    },
}

/// The error result of [`Behaviour::get_providers`].
#[derive(Debug, Clone)]
pub enum GetProvidersError {
    Timeout {
        key: record::Key,
        closest_peers: Vec<PeerId>,
    },
}

impl GetProvidersError {
    /// Gets the key for which the operation failed.
    pub fn key(&self) -> &record::Key {
        match self {
            GetProvidersError::Timeout { key, .. } => key,
        }
    }

    /// Extracts the key for which the operation failed,
    /// consuming the error.
    pub fn into_key(self) -> record::Key {
        match self {
            GetProvidersError::Timeout { key, .. } => key,
        }
    }
}

/// The result of publishing a provider record.
pub type AddProviderResult = Result<AddProviderOk, AddProviderError>;

/// The successful result of publishing a provider record.
#[derive(Debug, Clone)]
pub struct AddProviderOk {
    pub key: record::Key,
}

/// The possible errors when publishing a provider record.
#[derive(Debug, Clone)]
pub enum AddProviderError {
    Timeout { key: record::Key },
}

impl AddProviderError {
    /// Gets the key for which the operation failed.
    pub fn key(&self) -> &record::Key {
        match self {
            AddProviderError::Timeout { key, .. } => key,
        }
    }

    /// Extracts the key for which the operation failed,
    pub fn into_key(self) -> record::Key {
        match self {
            AddProviderError::Timeout { key, .. } => key,
        }
    }
}

} // verus! [port, K2]

impl From<kbucket::EntryView<kbucket::Key<PeerId>, Addresses>> for KadPeer {
    fn from(e: kbucket::EntryView<kbucket::Key<PeerId>, Addresses>) -> KadPeer {
        KadPeer {
            node_id: e.node.key.into_preimage(),
            multiaddrs: e.node.value.into_vec(),
            connection_ty: match e.status {
                NodeStatus::Connected => ConnectionType::Connected,
                NodeStatus::Disconnected => ConnectionType::NotConnected,
            },
        }
    }
}

verus! { // [port, K2] the query information
/// The context of a [`QueryInfo::AddProvider`] query.
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum AddProviderContext {
    /// The context is a [`Behaviour::start_providing`] operation.
    Publish,
    /// The context is periodic republishing of provider announcements
    /// initiated earlier via [`Behaviour::start_providing`].
    Republish,
}

/// The context of a [`QueryInfo::PutRecord`] query.
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum PutRecordContext {
    /// The context is a [`Behaviour::put_record`] operation.
    Publish,
    /// The context is periodic republishing of records stored
    /// earlier via [`Behaviour::put_record`].
    Republish,
    /// The context is periodic replication (i.e. without extending
    /// the record TTL) of stored records received earlier from another peer.
    Replicate,
    /// The context is a custom store operation targeting specific
    /// peers initiated by [`Behaviour::put_record_to`].
    Custom,
}

/// Information about a running query.
#[derive(Debug, Clone)]
pub enum QueryInfo {
    /// A query initiated by [`Behaviour::bootstrap`].
    Bootstrap {
        /// The targeted peer ID.
        peer: PeerId,
        /// The remaining random peer IDs to query, one per
        /// bucket that still needs refreshing.
        ///
        /// This is `None` if the initial self-lookup has not
        /// yet completed and `Some` with an exhausted iterator
        /// if bootstrapping is complete.
        remaining: Option<vec::IntoIter<kbucket::Key<PeerId>>>,
        step: ProgressStep,
    },

    /// A (repeated) query initiated by [`Behaviour::get_closest_peers`].
    GetClosestPeers {
        /// The key being queried (the preimage).
        key: Vec<u8>,
        /// Current index of events.
        step: ProgressStep,
        /// Specifies expected number of responding peers
        num_results: NonZeroUsize,
    },

    /// A (repeated) query initiated by [`Behaviour::get_providers`].
    GetProviders {
        /// The key for which to search for providers.
        key: record::Key,
        /// The number of providers found so far.
        providers_found: usize,
        /// Current index of events.
        step: ProgressStep,
    },

    /// A (repeated) query initiated by [`Behaviour::start_providing`].
    AddProvider {
        /// The record key.
        key: record::Key,
        /// The current phase of the query.
        phase: AddProviderPhase,
        /// The execution context of the query.
        context: AddProviderContext,
    },

    /// A (repeated) query initiated by [`Behaviour::put_record`].
    PutRecord {
        record: Record,
        /// The expected quorum of responses w.r.t. the replication factor.
        quorum: NonZeroUsize,
        /// The current phase of the query.
        phase: PutRecordPhase,
        /// The execution context of the query.
        context: PutRecordContext,
    },

    /// A (repeated) query initiated by [`Behaviour::get_record`].
    GetRecord {
        /// The key to look for.
        key: record::Key,
        /// Current index of events.
        step: ProgressStep,
        /// Did we find at least one record?
        found_a_record: bool,
        /// The peers closest to the `key` that were queried but did not return a record,
        /// i.e. the peers that are candidates for caching the record.
        cache_candidates: BTreeMap<kbucket::Distance, PeerId>,
    },
}

impl QueryInfo {
    /// Creates an event for a handler to issue an outgoing request in the
    /// context of a query.
    fn to_request(&self, query_id: crate::ports::kad::query::QueryPhaseId) -> (r: HandlerIn) // [fix, KAD-02] with the phase
        ensures request_of(*self, query_id.query, r), // [port, K3] contract: the request a query's peer is sent (§10 E2)
    {
        match &self {
            QueryInfo::Bootstrap { peer, .. } => HandlerIn::FindNodeReq {
                key: peer.to_bytes(),
                query_id,
            },
            QueryInfo::GetClosestPeers { key, .. } => HandlerIn::FindNodeReq {
                key: key.clone(),
                query_id,
            },
            QueryInfo::GetProviders { key, .. } => HandlerIn::GetProvidersReq {
                key: key.clone(),
                query_id,
            },
            QueryInfo::AddProvider { key, phase, .. } => match phase {
                AddProviderPhase::GetClosestPeers => HandlerIn::FindNodeReq {
                    key: key.to_vec(),
                    query_id,
                },
                AddProviderPhase::AddProvider {
                    provider_id,
                    external_addresses,
                    ..
                } => HandlerIn::AddProvider {
                    key: key.clone(),
                    provider: crate::ports::kad::protocol::KadPeer {
                        node_id: *provider_id,
                        multiaddrs: external_addresses.clone(),
                        connection_ty: crate::ports::kad::protocol::ConnectionType::Connected,
                    },
                    query_id,
                },
            },
            QueryInfo::GetRecord { key, .. } => HandlerIn::GetRecord {
                key: key.clone(),
                query_id,
            },
            QueryInfo::PutRecord { record, phase, .. } => match phase {
                PutRecordPhase::GetClosestPeers => HandlerIn::FindNodeReq {
                    key: record.key.to_vec(),
                    query_id,
                },
                PutRecordPhase::PutRecord { .. } => HandlerIn::PutRecord {
                    record: record.clone(),
                    query_id,
                },
            },
        }
    }

    /// [fix, KAD-01] Whether a reply answers a request of this query in its current phase: a reply of the kind the
    /// phase's requests ask for, and a GET_VALUE record for the key, a PUT_VALUE echo of the record (upstream: "TODO:
    /// must check that the response corresponds to the request"). An error is always the request's own.
    fn matches_response(&self, event: &HandlerEvent) -> (r: bool)
        ensures r == reply_matches(*self, *event),
    {
        match (self, event) {
            (QueryInfo::GetRecord { key, .. }, HandlerEvent::GetRecordRes { record, .. }) => match record {
                Some(r) => record::key_eq(&r.key, key),
                None => true,
            },
            (QueryInfo::GetProviders { .. }, HandlerEvent::GetProvidersRes { .. }) => true,
            (QueryInfo::PutRecord { record, phase: PutRecordPhase::PutRecord { .. }, .. }, HandlerEvent::PutRecordRes { key, value, .. }) => {
                let same_key = record::key_eq(key, &record.key);
                let same_value = *value == record.value;
                proof { if same_value { assert(value@ == record.value@); } }
                same_key && same_value
            }
            (QueryInfo::GetClosestPeers { .. }, HandlerEvent::FindNodeRes { .. }) => true,
            (QueryInfo::Bootstrap { .. }, HandlerEvent::FindNodeRes { .. }) => true,
            (QueryInfo::PutRecord { phase: PutRecordPhase::GetClosestPeers, .. }, HandlerEvent::FindNodeRes { .. }) => true,
            (QueryInfo::AddProvider { phase: AddProviderPhase::GetClosestPeers, .. }, HandlerEvent::FindNodeRes { .. }) => true,
            (_, HandlerEvent::QueryError { .. }) => true,
            _ => false,
        }
    }
}

/// The phases of a [`QueryInfo::AddProvider`] query.
#[derive(Debug, Clone)]
pub enum AddProviderPhase {
    /// The query is searching for the closest nodes to the record key.
    GetClosestPeers,

    /// The query advertises the local node as a provider for the key to
    /// the closest nodes to the key.
    AddProvider {
        /// The local peer ID that is advertised as a provider.
        provider_id: PeerId,
        /// The external addresses of the provider being advertised.
        external_addresses: Vec<Multiaddr>,
        /// Query statistics from the finished `GetClosestPeers` phase.
        get_closest_peers_stats: QueryStats,
    },
}

/// The phases of a [`QueryInfo::PutRecord`] query.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PutRecordPhase {
    /// The query is searching for the closest nodes to the record key.
    GetClosestPeers,

    /// The query is replicating the record to the closest nodes to the key.
    PutRecord {
        /// A list of peers the given record has been successfully replicated to.
        success: Vec<PeerId>,
        /// Query statistics from the finished `GetClosestPeers` phase.
        get_closest_peers_stats: QueryStats,
    },
}
} // verus! [port, K2]

/// A mutable reference to a running query.
pub struct QueryMut<'a> {
    query: &'a mut Query,
}

impl QueryMut<'_> {
    pub fn id(&self) -> QueryId {
        self.query.id()
    }

    /// Gets information about the type and state of the query.
    pub fn info(&self) -> &QueryInfo {
        &self.query.info
    }

    /// Gets execution statistics about the query.
    ///
    /// For a multi-phase query such as `put_record`, these are the
    /// statistics of the current phase.
    pub fn stats(&self) -> &QueryStats {
        self.query.stats()
    }

    /// Finishes the query asap, without waiting for the
    /// regular termination conditions.
    pub fn finish(&mut self) {
        self.query.finish()
    }
}

/// An immutable reference to a running query.
pub struct QueryRef<'a> {
    query: &'a Query,
}

impl QueryRef<'_> {
    pub fn id(&self) -> QueryId {
        self.query.id()
    }

    /// Gets information about the type and state of the query.
    pub fn info(&self) -> &QueryInfo {
        &self.query.info
    }

    /// Gets execution statistics about the query.
    ///
    /// For a multi-phase query such as `put_record`, these are the
    /// statistics of the current phase.
    pub fn stats(&self) -> &QueryStats {
        self.query.stats()
    }
}

verus! { // [port, K3] the type of `bootstrap`'s error, visible to the verifier
/// An operation failed to due no known peers in the routing table.
#[derive(Debug, Clone)]
pub struct NoKnownPeers();
} // verus! [port, K3]

impl fmt::Display for NoKnownPeers {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "No known peers.")
    }
}

impl std::error::Error for NoKnownPeers {}

verus! { // [port, K3]
/// The possible outcomes of [`Behaviour::add_address`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RoutingUpdate {
    /// The given peer and address has been added to the routing
    /// table.
    Success,
    /// The peer and address is pending insertion into
    /// the routing table, if a disconnected peer fails
    /// to respond. If the given peer and address ends up
    /// in the routing table, [`Event::RoutingUpdated`]
    /// is eventually emitted.
    Pending,
    /// The routing table update failed, either because the
    /// corresponding bucket for the peer is full and the
    /// pending slot(s) are occupied, or because the given
    /// peer ID is deemed invalid (e.g. refers to the local
    /// peer ID).
    Failed,
}
} // verus! [port, K3]

verus! { // [port, K2] 
#[derive(PartialEq, Copy, Clone, Debug)]
pub enum Mode {
    Client,
    Server,
}
} // verus! [port, K2]

impl fmt::Display for Mode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Mode::Client => write!(f, "client"),
            Mode::Server => write!(f, "server"),
        }
    }
}

fn to_comma_separated_list<T>(confirmed_external_addresses: &[T]) -> String
where
    T: ToString,
{
    confirmed_external_addresses
        .iter()
        .map(|addr| addr.to_string())
        .collect::<Vec<_>>()
        .join(", ")
}
