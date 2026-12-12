//! Port of rust-libp2p `protocols/kad/src/query.rs` (pinned: third_party/libp2p-kad.lock).
//! Seeded verbatim by scripts/port_seed_kad.py (import re-anchoring and dropping proc-macro
//! attributes only); every further edit is logged in docs/ghost-log/libp2p/port-audit.md.

// Copyright 2019 Parity Technologies (UK) Ltd.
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

mod peers;

use std::{num::NonZeroUsize, time::Duration};

use crate::ports::kad::shims::either::Either;
use crate::ports::kad::shims::fnv::FnvHashMap;
use crate::ports::kad::shims::libp2p_core::Multiaddr;
use crate::ports::kad::shims::libp2p_identity::PeerId;
use peers::{
    PeersIterState,
    closest::{ClosestPeersIter, ClosestPeersIterConfig, disjoint::{ClosestDisjointPeersIter, contact_of}},
    fixed::FixedPeersIter,
};
use crate::ports::kad::shims::smallvec::SmallVec;
pub(crate) use peers::closest::learn_cands; // [port, K3-5] the behaviour's response arms read it
pub(crate) use peers::closest::disjoint::cands_outcome; // [port, K7-2] and the disjoint paths' outcomes
use crate::ports::kad::shims::web_time::Instant;
use vstd::prelude::*; // [port, K2]
#[allow(unused_imports)]
use vstd::std_specs::iter::IteratorSpec; // [port, K3]
use crate::ports::kad::shims::std_specs::abort; // [port, K3]
use crate::protocol::Kademlia::types as spec; // [port, K3]
use crate::ports::kad::surface::views::peer_rank; // [port, K3]

use crate::ports::kad::{
    ALPHA_VALUE, K_VALUE, QueryInfo,
    behaviour::PeerInfo,
    handler::HandlerIn,
    kbucket::{Key, KeyBytes},
};

/// A `QueryPool` provides an aggregate state machine for driving `Query`s to completion.
///
/// Internally, a `Query` is in turn driven by an underlying `QueryPeerIter`
/// that determines the peer selection strategy, i.e. the order in which the
/// peers involved in the query should be contacted.
verus! { // [port, K2] opaque to the verifier (a field of `Behaviour`); [port, K3] opened
pub(crate) struct QueryPool {
    next_id: usize,
    config: QueryConfig,
    queries: FnvHashMap<QueryId, Query>,
}

broadcast use { // [port, K3] the pool's hash map: its key model and its hasher
    crate::ports::kad::shims::fnv::axiom_fnv_builds_valid_hashers,
    crate::ports::raftrs::shims::group_get_mut, crate::ports::hash_wf::group_hash_wf,
    crate::ports::kad::shims::std_specs::axiom_query_id_key_model, crate::ports::hash_wf::group_tables_wf}; // group_tables_wf: [trusted, Verus 0.2026.12] see ports/hash_wf.rs

/// [port, K3, T9-call] `K_VALUE`, a constant outside `verus!`.
#[verifier::external_body]
pub(crate) fn k_value() -> (r: NonZeroUsize)
    ensures r.get() == 20,
{
    K_VALUE
}

impl QueryPool {
    /// [port, K3] The pool's queries, by identifier.
    pub(crate) closed spec fn pool(&self) -> Map<QueryId, Query> { self.queries@ }

    /// [port, K3] The next identifier.
    pub(crate) closed spec fn spec_next_id(&self) -> nat { self.next_id as nat }

    /// [port, K3] The pool's configuration.
    pub(crate) closed spec fn spec_config(&self) -> QueryConfig { self.config }

    /// [port, K3] The pool's query numbered `m`, if any.
    pub(crate) closed spec fn at(&self, m: nat) -> Option<Query> {
        if exists|q: QueryId| #[trigger] self.queries@.contains_key(q) && q.0 == m {
            Some(self.queries@[choose|q: QueryId| #[trigger] self.queries@.contains_key(q) && q.0 == m])
        } else { None }
    }

    /// [port, K3] A query of the pool is found by its number; a number of none is found empty.
    pub(crate) proof fn lemma_at(&self, q: QueryId)
        ensures
            self.pool().contains_key(q) ==> self.at(q.idx()) == Some(self.pool()[q]),
            !self.pool().contains_key(q) ==> self.at(q.idx()) is None,
    {
        if self.pool().contains_key(q) {
            let q2 = choose|q2: QueryId| #[trigger] self.queries@.contains_key(q2) && q2.0 == q.0;
            assert(q2 == q);
        } else if exists|q2: QueryId| #[trigger] self.queries@.contains_key(q2) && q2.0 == q.0 {
            let q2 = choose|q2: QueryId| #[trigger] self.queries@.contains_key(q2) && q2.0 == q.0;
            assert(q2 == q);
        }
    }

    /// [port, K3] The query found by a number is the pool's query filed under that number.
    pub(crate) proof fn lemma_at_idx(&self, m: nat)
        requires self.wf(),
        ensures self.at(m) matches Some(pq) ==> self.pool().contains_key(pq.spec_id()) && pq == self.pool()[pq.spec_id()]
            && pq.spec_id().idx() == m,
    {
        if exists|q: QueryId| #[trigger] self.queries@.contains_key(q) && q.0 == m {
            let q = choose|q: QueryId| #[trigger] self.queries@.contains_key(q) && q.0 == m;
            assert(self.queries@[q].spec_id() == q);
        }
    }

    /// [port, K3] A field other than the iterator, the info and the identifier changes none of the views (the requests
    /// parked for a dial, `pending_rpcs`, the statistics, and [K3-4b] the address book).
    pub(crate) proof fn lemma_views_frame(a: Query, b: Query)
        requires a.peers.peer_iter == b.peers.peer_iter, a.info == b.info, a.id == b.id, // [port, K3-4b] the address book too
            a.phase == b.phase, // [fix, KAD-02]

        ensures a.wf() == b.wf(), a.cands() == b.cands(), a.keeps(&b), a.spec_finished() == b.spec_finished(),
            a.looks_up() == b.looks_up(), a.members() == b.members(),
            a.emitted() == b.emitted(), // [port, K3-5]
            a.same_paths(&b), // [port, K7-2]
    {
    }

    /// [port, K3] What the pool's invariant says of each query: well formed, filed under its own identifier, older
    /// than the next identifier.
    pub(crate) proof fn lemma_wf_ids(&self)
        requires self.wf(),
        ensures forall|q: QueryId| #[trigger] self.pool().contains_key(q) ==> self.pool()[q].wf()
            && self.pool()[q].spec_id() == q && q.idx() < self.spec_next_id(),
    {
    }

    /// [port, K3] A pool is well formed when its queries are, each filed under its own identifier, older than the next.
    pub(crate) proof fn lemma_wf_of(&self)
        requires forall|q: QueryId| #[trigger] self.pool().contains_key(q) ==> self.pool()[q].wf()
            && self.pool()[q].spec_id() == q && q.idx() < self.spec_next_id(),
        ensures self.wf(),
    {
        assert forall|q: QueryId| #[trigger] self.queries@.contains_key(q) implies self.queries@[q].wf()
            && self.queries@[q].spec_id() == q && q.0 < self.next_id by {
            assert(self.pool().contains_key(q));
        }
    }

    /// [port, K3] Numbers that no query of the pool has are found empty.
    pub(crate) proof fn lemma_at_none(&self, m: nat)
        requires forall|q: QueryId| #[trigger] self.pool().contains_key(q) ==> q.idx() != m,
        ensures self.at(m) is None,
    {
        if exists|q: QueryId| #[trigger] self.queries@.contains_key(q) && q.0 == m {
            let q = choose|q: QueryId| #[trigger] self.queries@.contains_key(q) && q.0 == m;
            assert(self.pool().contains_key(q));
        }
    }

    /// [port, K3] A pool that holds one more query, the others unchanged, finds the others as before.
    pub(crate) proof fn lemma_at_insert(&self, o: &Self, r: QueryId, m: nat)
        requires
            self.pool().dom() == o.pool().dom().insert(r),
            forall|q: QueryId| q != r && #[trigger] o.pool().contains_key(q) ==> self.pool()[q] == o.pool()[q],
            m != r.idx(),
        ensures self.at(m) == o.at(m),
    {
        if exists|q: QueryId| #[trigger] o.queries@.contains_key(q) && q.0 == m {
            let q = choose|q: QueryId| #[trigger] o.queries@.contains_key(q) && q.0 == m;
            o.lemma_at(q);
            self.lemma_at(q);
        } else {
            assert forall|q: QueryId| #[trigger] self.pool().contains_key(q) implies q.idx() != m by {
                if q != r { assert(o.pool().contains_key(q)); }
            }
        }
    }

    /// [port, K3] The pool's invariant: every query is well formed, filed under its own identifier, and older
    /// than the next identifier.
    #[verifier::prophetic]
    pub(crate) closed spec fn wf(&self) -> bool {
        forall|q: QueryId| #[trigger] self.queries@.contains_key(q) ==> self.queries@[q].wf()
            && self.queries@[q].spec_id() == q && q.0 < self.next_id
    }
}
} // verus! [port, K2]

verus! { // [port, K3]
/// The observable states emitted by [`QueryPool::poll`].
pub(crate) enum QueryPoolState<'a> {
    /// The pool is idle, i.e. there are no queries to process.
    Idle,
    /// At least one query is waiting for results. `Some(request)` indicates
    /// that a new request is now being waited on.
    Waiting(Option<(&'a mut Query, PeerId)>),
    /// A query has finished.
    Finished(Query),
    /// A query has timed out.
    Timeout(Query),
}
} // verus! [port, K3]

verus! { // [port, K2]
impl QueryPool {
    /// Creates a new `QueryPool` with the given configuration.
    pub(crate) fn new(config: QueryConfig) -> (r: Self)
        ensures r.wf(), r.pool() == Map::<QueryId, Query>::empty(), r.spec_next_id() == 0, r.spec_config() == config, // [port, K3] contract
    {
        QueryPool {
            next_id: 0,
            config,
            queries: Default::default(),
        }
    }

}
} // verus! [port, K2]

verus! { // [port, K2]
impl QueryPool {
    /// Gets a reference to the `QueryConfig` used by the pool.
    /// Adds a query to the pool that contacts a fixed set of peers.
    #[verifier::external_body] // [port, K2] the pool is opaque; signature-level; [port, K3] the next identifier, then
                                // `continue_fixed` (whose body is verified): trusted for that glue
    pub(crate) fn add_fixed<I>(&mut self, peers: I, info: QueryInfo) -> (r: QueryId)
    where
        I: IntoIterator<Item = PeerId>,
        requires old(self).wf(), // [port, K3] contract
        ensures
            self.pool()[r].spec_phase() == 0, // [fix, KAD-02] a new query's first phase
            r.idx() == old(self).spec_next_id(), self.spec_next_id() == old(self).spec_next_id() + 1,
            self.wf(), self.spec_config() == old(self).spec_config(),
            self.pool().dom() == old(self).pool().dom().insert(r),
            forall|q: QueryId| q != r && #[trigger] old(self).pool().contains_key(q) ==> self.pool()[q] == old(self).pool()[q],
            self.pool()[r].spec_id() == r && self.pool()[r].spec_info() == info && !self.pool()[r].looks_up()
                && !self.pool()[r].spec_finished() && !self.pool()[r].is_disjoint()
                && self.pool()[r].members() == crate::ports::kad::shims::std_specs::into_iter_remaining::<PeerId, I>(peers).to_set(),
            self.pool()[r].emitted() == Set::<PeerId>::empty(), // [port, K3-5]
    {
        let id = self.next_query_id();
        self.continue_fixed(id, peers, info, 0); // [fix, KAD-02] a new query's first phase
        id
    }

    /// Adds a query to the pool that iterates towards the closest peers to the target.
    #[verifier::external_body] // [port, K2] the pool is opaque; signature-level; [port, K3] the next identifier, then
                                // `continue_iter_closest` (whose body is verified): trusted for that glue
    pub(crate) fn add_iter_closest<T, I>(&mut self, target: T, peers: I, info: QueryInfo) -> (r: QueryId)
    where
        T: Into<KeyBytes> + Clone,
        I: IntoIterator<Item = Key<PeerId>>,
        requires // [port, K3] contract
            old(self).wf(),
            forall|i: int| 0 <= i < crate::ports::kad::shims::std_specs::into_iter_remaining::<Key<PeerId>, I>(peers).len() ==>
                crate::ports::kad::kbucket::honest_key(#[trigger] crate::ports::kad::shims::std_specs::into_iter_remaining::<Key<PeerId>, I>(peers)[i]),
        ensures
            self.pool()[r].spec_phase() == 0, // [fix, KAD-02] a new query's first phase
            r.idx() == old(self).spec_next_id(), self.spec_next_id() == old(self).spec_next_id() + 1,
            self.wf(), self.spec_config() == old(self).spec_config(),
            self.pool().dom() == old(self).pool().dom().insert(r),
            forall|q: QueryId| q != r && #[trigger] old(self).pool().contains_key(q) ==> self.pool()[q] == old(self).pool()[q],
            self.pool()[r].spec_id() == r && self.pool()[r].spec_info() == info && self.pool()[r].looks_up()
                && !self.pool()[r].spec_finished() && self.pool()[r].spec_target() == crate::ports::kad::kbucket::into_kb(target),
            self.pool()[r].is_disjoint() == old(self).spec_config().disjoint_query_paths, // [port, K7-2]
            // [port, K7-2] with disjoint paths, one path per unit of parallelism, each with the lookup's candidates
            self.pool()[r].is_disjoint() ==> self.pool()[r].npaths() == old(self).spec_config().parallelism.get() && self.pool()[r].npaths() >= 1
                && self.pool()[r].owner() == Map::<spec::PeerId, nat>::empty()
                && forall|i: int| 0 <= i < self.pool()[r].npaths() ==> #[trigger] self.pool()[r].path_cands(i) == self.pool()[r].cands()
                    && !self.pool()[r].path_done(i),
            self.pool()[r].spec_num_results() == num_results_of(info, old(self).spec_config()),
            // the lookup starts from the first `K_VALUE` peers given, none contacted
            forall|x: spec::PeerId| #[trigger] self.pool()[r].cands().contains_key(x) <==> exists|j: int|
                0 <= j < crate::ports::kad::shims::std_specs::into_iter_remaining::<Key<PeerId>, I>(peers).len() && j < 20
                && peer_rank((#[trigger] crate::ports::kad::shims::std_specs::into_iter_remaining::<Key<PeerId>, I>(peers)[j]).spec_preimage()) == x,
            forall|x: spec::PeerId| #[trigger] self.pool()[r].cands().contains_key(x)
                ==> self.pool()[r].cands()[x] == spec::Cand::NotContacted,
    {
        let id = self.next_query_id();
        self.continue_iter_closest(id, target, peers, info, 0); // [fix, KAD-02] a new query's first phase
        id
    }

    pub(crate) fn config(&self) -> (r: &QueryConfig)
        ensures *r == self.spec_config(), // [port, K3] contract
    {
        &self.config
    }
}
} // verus! [port, K2]

impl QueryPool {

    /// Returns an iterator over the queries in the pool.
    pub(crate) fn iter(&self) -> impl Iterator<Item = &Query> {
        self.queries.values()
    }

    /// Returns an iterator that allows modifying each query in the pool.
    pub(crate) fn iter_mut(&mut self) -> impl Iterator<Item = &mut Query> {
        self.queries.values_mut()
    }

}

verus! { // [port, K7-1]
impl QueryPool {
    /// Adds a query to the pool that iterates towards the closest peers to the target.
    #[verifier::external_body] // [port, K7-1] trusted for the glue, as `add_iter_closest`
    // [port, K3, T13-shell] the target and the known peers are taken as the iterators' `with_config` take them
    // (`into`, the first `K_VALUE`) and the body is `continue_iter_closest_collected`, in `verus!`
    pub(crate) fn continue_iter_closest<T, I>(
        &mut self,
        id: QueryId,
        target: T,
        peers: I,
        info: QueryInfo,
        phase: usize, // [fix, KAD-02]
    ) where
        T: Into<KeyBytes> + Clone,
        I: IntoIterator<Item = Key<PeerId>>,
        requires // [port, K7-1] contract (the bootstrap arms continue a query under its identifier)
            old(self).wf(), !old(self).pool().contains_key(id), id.idx() < old(self).spec_next_id(),
            forall|i: int| 0 <= i < crate::ports::kad::shims::std_specs::into_iter_remaining::<Key<PeerId>, I>(peers).len() ==>
                crate::ports::kad::kbucket::honest_key(#[trigger] crate::ports::kad::shims::std_specs::into_iter_remaining::<Key<PeerId>, I>(peers)[i]),
        ensures
            self.wf(), self.spec_next_id() == old(self).spec_next_id(), self.spec_config() == old(self).spec_config(),
            self.pool().dom() == old(self).pool().dom().insert(id),
            forall|q: QueryId| q != id && #[trigger] old(self).pool().contains_key(q) ==> self.pool()[q] == old(self).pool()[q],
            self.pool()[id].spec_id() == id && self.pool()[id].spec_info() == info && self.pool()[id].looks_up()
                && !self.pool()[id].spec_finished() && self.pool()[id].spec_target() == crate::ports::kad::kbucket::into_kb(target),
            self.pool()[id].spec_phase() == phase, // [fix, KAD-02]
            self.pool()[id].is_disjoint() == old(self).spec_config().disjoint_query_paths, // [port, K7-2]
            // [port, K7-2] with disjoint paths, one path per unit of parallelism, each with the lookup's candidates
            self.pool()[id].is_disjoint() ==> self.pool()[id].npaths() == old(self).spec_config().parallelism.get() && self.pool()[id].npaths() >= 1
                && self.pool()[id].owner() == Map::<spec::PeerId, nat>::empty()
                && forall|i: int| 0 <= i < self.pool()[id].npaths() ==> #[trigger] self.pool()[id].path_cands(i) == self.pool()[id].cands()
                    && !self.pool()[id].path_done(i),
            self.pool()[id].spec_num_results() == num_results_of(info, old(self).spec_config()),
            // the lookup starts from the first `K_VALUE` peers given, none contacted
            forall|x: spec::PeerId| #[trigger] self.pool()[id].cands().contains_key(x) <==> exists|j: int|
                0 <= j < crate::ports::kad::shims::std_specs::into_iter_remaining::<Key<PeerId>, I>(peers).len() && j < 20
                && peer_rank((#[trigger] crate::ports::kad::shims::std_specs::into_iter_remaining::<Key<PeerId>, I>(peers)[j]).spec_preimage()) == x,
            forall|x: spec::PeerId| #[trigger] self.pool()[id].cands().contains_key(x)
                ==> self.pool()[id].cands()[x] == spec::Cand::NotContacted,
    {
        let target = target.into();
        let known = peers.into_iter().take(K_VALUE.get()).collect::<Vec<_>>();
        self.continue_iter_closest_collected(id, target, known, info, phase)
    }
}
} // verus! [port, K7-1]

verus! { // [port, K3]
impl QueryPool {
    /// Continues an earlier query with a fixed set of peers, reusing
    /// the given query ID, which must be from a query that finished
    /// earlier.
    // [port, K3, T13-shell] the peers are collected here (`FixedPeersIter::new` collects them) and the body is
    // `continue_fixed_collected`
    #[verifier::external_body] // [port, K3] the generic collection; trusted for the glue (the body is verified)
    pub(crate) fn continue_fixed<I>(&mut self, id: QueryId, peers: I, info: QueryInfo, phase: usize) // [fix, KAD-02] phase
    where
        I: IntoIterator<Item = PeerId>,
        requires
            old(self).wf(), !old(self).pool().contains_key(id), id.idx() < old(self).spec_next_id(), // [port, K3] contract
        ensures
            self.wf(), self.spec_next_id() == old(self).spec_next_id(), self.spec_config() == old(self).spec_config(),
            self.pool().dom() == old(self).pool().dom().insert(id),
            forall|q: QueryId| q != id && #[trigger] old(self).pool().contains_key(q) ==> self.pool()[q] == old(self).pool()[q],
            self.pool()[id].spec_id() == id && self.pool()[id].spec_info() == info && !self.pool()[id].looks_up()
                && self.pool()[id].members() == crate::ports::kad::shims::std_specs::into_iter_remaining::<PeerId, I>(peers).to_set()
                && !self.pool()[id].spec_finished() && !self.pool()[id].is_disjoint(),
            self.pool()[id].emitted() == Set::<PeerId>::empty(), // [port, K3-5]
            self.pool()[id].spec_phase() == phase, // [fix, KAD-02]
    {
        let peers = peers.into_iter().collect::<Vec<_>>();
        self.continue_fixed_collected(id, peers, info, phase)
    }

    /// Continues an earlier query with a fixed set of peers, reusing the given query ID (the body of
    /// `continue_fixed` over the collected peers).
    pub(crate) fn continue_fixed_collected(&mut self, id: QueryId, peers: Vec<PeerId>, info: QueryInfo, phase: usize)
        requires
            old(self).wf(), !old(self).pool().contains_key(id), id.idx() < old(self).spec_next_id(), // [port, K3] contract
        ensures
            self.wf(), self.spec_next_id() == old(self).spec_next_id(), self.spec_config() == old(self).spec_config(),
            self.pool().dom() == old(self).pool().dom().insert(id),
            forall|q: QueryId| q != id && #[trigger] old(self).pool().contains_key(q) ==> self.pool()[q] == old(self).pool()[q],
            // the new query publishes to the given peers
            self.pool()[id].spec_id() == id && self.pool()[id].spec_info() == info && !self.pool()[id].looks_up()
                && self.pool()[id].members() == peers@.to_set() && !self.pool()[id].spec_finished() && !self.pool()[id].is_disjoint(),
            self.pool()[id].emitted() == Set::<PeerId>::empty(), // [port, K3-5]
            self.pool()[id].spec_phase() == phase, // [fix, KAD-02]
    {
        // [port, K2] `assert!` -> `abort` (requires false)
        if self.queries.contains_key(&id) { abort("assertion failed: !self.queries.contains_key(&id)"); }
        let parallelism = self.config.replication_factor;
        let peer_iter = QueryPeerIter::Fixed(FixedPeersIter::new_collected(peers, parallelism)); // [port, K3, T13-shell]
        let query = Query::new(id, phase, peer_iter, info);
        self.queries.insert(id, query);
    }

    /// Adds a query to the pool that iterates towards the closest peers to the target (the body of
    /// `continue_iter_closest` over the collected target and known peers).
    pub(crate) fn continue_iter_closest_collected(&mut self, id: QueryId, target: KeyBytes, known: Vec<Key<PeerId>>,
        info: QueryInfo, phase: usize) // [fix, KAD-02] phase
        requires
            old(self).wf(), !old(self).pool().contains_key(id), id.idx() < old(self).spec_next_id(), // [port, K3] contract
            forall|j: int| 0 <= j < known@.len() ==> (#[trigger] known@[j]).spec_bytes()
                == crate::ports::kad::kbucket::kb_of(crate::ports::kad::shims::libp2p_identity::peer_bytes(known@[j].spec_preimage())),
        ensures
            self.wf(), self.spec_next_id() == old(self).spec_next_id(), self.spec_config() == old(self).spec_config(),
            self.pool().dom() == old(self).pool().dom().insert(id),
            forall|q: QueryId| q != id && #[trigger] old(self).pool().contains_key(q) ==> self.pool()[q] == old(self).pool()[q],
            // the new query looks up from the known peers, none contacted
            self.pool()[id].spec_id() == id && self.pool()[id].spec_info() == info && self.pool()[id].looks_up()
                && !self.pool()[id].spec_finished() && self.pool()[id].spec_target() == target,
            self.pool()[id].spec_phase() == phase, // [fix, KAD-02]
            self.pool()[id].is_disjoint() == old(self).spec_config().disjoint_query_paths, // [port, K7-2]
            // [port, K7-2] with disjoint paths, one path per unit of parallelism, each with the lookup's candidates
            self.pool()[id].is_disjoint() ==> self.pool()[id].npaths() == old(self).spec_config().parallelism.get() && self.pool()[id].npaths() >= 1
                && self.pool()[id].owner() == Map::<spec::PeerId, nat>::empty()
                && forall|i: int| 0 <= i < self.pool()[id].npaths() ==> #[trigger] self.pool()[id].path_cands(i) == self.pool()[id].cands()
                    && !self.pool()[id].path_done(i),
            self.pool()[id].spec_num_results() == num_results_of(info, old(self).spec_config()),
            forall|x: spec::PeerId| #[trigger] self.pool()[id].cands().contains_key(x)
                <==> exists|j: int| 0 <= j < known@.len() && peer_rank((#[trigger] known@[j]).spec_preimage()) == x,
            forall|x: spec::PeerId| #[trigger] self.pool()[id].cands().contains_key(x)
                ==> self.pool()[id].cands()[x] == spec::Cand::NotContacted,
    {
        let num_results = match info {
            QueryInfo::GetClosestPeers {
                num_results: val, ..
            } => val,
            QueryInfo::Bootstrap { .. } => k_value(), // [port, K3, T9-call] `K_VALUE`
            _ => self.config.replication_factor,
        };

        let cfg = ClosestPeersIterConfig {
            num_results,
            parallelism: self.config.parallelism,
            ..ClosestPeersIterConfig::default()
        };

        let peer_iter = if self.config.disjoint_query_paths {
            // [port, K7-2, T13-shell] `ClosestDisjointPeersIter::with_config(cfg, target, known)` (a generic shell) -> its
            // body over the collected peers, `with_config_collected` (verified; `known` is already at most `K_VALUE` long)
            let d = ClosestDisjointPeersIter::with_config_collected(cfg, target, known);
            proof { // [port, K7-2, I]
                ClosestDisjointPeersIter::lemma_fresh(d);
                assert(d.path(0).cands() == d.ucands());
            }
            QueryPeerIter::ClosestDisjoint(d)
        } else {
            QueryPeerIter::Closest(ClosestPeersIter::with_config_collected(cfg, target, known)) // [port, K3, T13-shell]
        };

        let query = Query::new(id, phase, peer_iter, info);
        self.queries.insert(id, query);
    }

    fn next_query_id(&mut self) -> (r: QueryId)
        ensures // [port, K3] contract: the next identifier, then one more
            r.0 == old(self).next_id, self.next_id == old(self).next_id + 1,
            self.queries == old(self).queries, self.config == old(self).config,
    {
        let id = QueryId(self.next_id);
        // [port, T-A17] `wrapping_add(1)` aborts instead of wrapping (KG19 was a universal axiom; a wrapped identifier would be reused)
        self.next_id = crate::ports::kad::shims::std_specs::checked_inc_usize(self.next_id);
        id
    }

    /// Returns a reference to a query with the given ID, if it is in the pool.
    pub(crate) fn get(&self, id: &QueryId) -> (r: Option<&Query>)
        ensures // [port, K3] contract
            r matches Some(q) ==> self.pool().contains_key(*id) && *q == self.pool()[*id],
            r is None ==> !self.pool().contains_key(*id),
    {
        self.queries.get(id)
    }

    /// Gets the current size of the pool, i.e. the number of running queries.
    /// [port, K3-7] enters `verus!` (the jobs' capacity reads it)
    pub(crate) fn size(&self) -> usize {
        self.queries.len()
    }

    /// [port, K3-4b, T3] The pool's identifiers: the behaviour's `for query in self.queries.iter_mut()` becomes a loop
    /// over them with `get_mut` (as in `poll`).
    pub(crate) fn ids_k3(&self) -> (r: Vec<QueryId>)
        ensures r@.to_set() == self.pool().dom(), r@.no_duplicates(),
    {
        crate::ports::kad::shims::std_specs::hash_keys(&self.queries)
    }

    /// Returns a mutablereference to a query with the given ID, if it is in the pool.
    #[verifier::deprecated_postcondition_mut_ref_style(false)] // [port, K3]
    pub(crate) fn get_mut(&mut self, id: &QueryId) -> (r: Option<&mut Query>)
        ensures // [port, K3] contract: the query, and the pool holds what the caller leaves in it
            r matches Some(q) ==> old(self).pool().contains_key(*id) && *q == old(self).pool()[*id]
                && final(self).pool() == old(self).pool().insert(*id, *final(q)),
            r is None ==> !old(self).pool().contains_key(*id) && final(self).pool() == old(self).pool(),
            final(self).spec_next_id() == old(self).spec_next_id(),
            final(self).spec_config() == old(self).spec_config(),
    {
        self.queries.get_mut(id)
    }

}
} // verus! [port, K3]

verus! { // [port, K3]
/// [port, K3] The number of results a lookup aims at (`continue_iter_closest`): the application's for a closest-peers
/// query, `K_VALUE` for a bootstrap, the replication factor otherwise.
pub(crate) open spec fn num_results_of(info: QueryInfo, cfg: QueryConfig) -> nat {
    match info {
        QueryInfo::GetClosestPeers { num_results, .. } => num_results.get() as nat,
        QueryInfo::Bootstrap { .. } => 20,
        _ => cfg.replication_factor.get() as nat,
    }
}

/// [port, K7-2] The paths of `n` after a reply from `src` reporting the peers `cl` reached `o` (`on_success`): unchanged
/// if the union view is; otherwise the owner's path learns the reply and every other path waiting for `src` learns it
/// answered.
pub(crate) open spec fn success_paths(o: Query, n: Query, src: spec::PeerId, cl: Seq<spec::PeerId>) -> bool {
    forall|i: int| 0 <= i < n.npaths() ==> #[trigger] n.path_done(i) == o.path_done(i)
        && n.path_cands(i) == (if n.cands() == o.cands() { o.path_cands(i) }
            else if i == o.owner()[src] as int { if o.path_done(i) { o.path_cands(i) } else { learn_cands(o.path_cands(i), src, cl) } }
            else { cands_outcome(o.path_cands(i), o.path_done(i), src, spec::Cand::Succeeded) })
}

/// [port, K3-5] The query takes the outcome of its request to `src`: it looks up, waits for `src` (or timed it out),
/// and has not finished; [fix, KAD-10] with disjoint paths, even when every path has finished (the outcome is recorded
/// for good).
pub(crate) open spec fn takes(q: Query, src: spec::PeerId) -> bool {
    &&& q.looks_up() && (!q.spec_finished() || q.is_disjoint()) && q.cands().contains_key(src)
    &&& (q.cands()[src] == spec::Cand::Waiting || q.cands()[src] == spec::Cand::Unresponsive)
}

/// [port, K7-2] The paths of `n` after the request to `src` failed (`on_failure`): unchanged if the union view is;
/// otherwise every path waiting for `src` fails it.
pub(crate) open spec fn failure_paths(o: Query, n: Query, src: spec::PeerId) -> bool {
    forall|i: int| 0 <= i < n.npaths() ==> #[trigger] n.path_done(i) == o.path_done(i)
        && n.path_cands(i) == (if n.cands() == o.cands() { o.path_cands(i) }
            else { cands_outcome(o.path_cands(i), o.path_done(i), src, spec::Cand::Failed) })
}

/// [port, K7-2] Path `i` of `n` is path `i` of `o` after `next`, over the union view of `o` (`x`: the peer it contacted):
/// it moved, and a path it finished is ready.
pub(crate) open spec fn path_after(o: Query, n: Query, i: int, x: Option<spec::PeerId>) -> bool {
    &&& crate::ports::kad::query_log::moved(o.path_cands(i), o.path_done(i), n.path_cands(i), n.path_done(i), o.cands(), x)
    &&& n.path_done(i) && !o.path_done(i) ==> crate::protocol::Kademlia::lookup_defs::ready(n.path_cands(i),
            n.spec_num_results(), crate::ports::kad::surface::views::key_of_kb(n.spec_target()))
}

/// [port, K7-2] The paths of `n` are those of `o` after `next`, `p` the peer contacted (if any): every path moved, and
/// the contacted peer is owned by the path that contacted it.
pub(crate) open spec fn paths_after(o: Query, n: Query, p: Option<PeerId>) -> bool {
    &&& n.is_disjoint() == o.is_disjoint() && n.npaths() == o.npaths()
    &&& if n.is_disjoint() && p is Some {
            &&& !o.owner().contains_key(peer_rank(p->Some_0)) && n.owner().contains_key(peer_rank(p->Some_0))
            &&& n.owner() == o.owner().insert(peer_rank(p->Some_0), n.owner()[peer_rank(p->Some_0)])
            &&& n.owner()[peer_rank(p->Some_0)] < n.npaths()
            // the contacting path: the peer was a candidate it had not contacted, now waited for
            &&& o.path_cands(n.owner()[peer_rank(p->Some_0)] as int).contains_key(peer_rank(p->Some_0))
            &&& o.path_cands(n.owner()[peer_rank(p->Some_0)] as int)[peer_rank(p->Some_0)] == spec::Cand::NotContacted
            &&& n.path_cands(n.owner()[peer_rank(p->Some_0)] as int)[peer_rank(p->Some_0)] == spec::Cand::Waiting
            &&& !n.path_done(n.owner()[peer_rank(p->Some_0)] as int)
        } else { n.owner() == o.owner() }
    &&& forall|i: int| 0 <= i < n.npaths() ==> #[trigger] path_after(o, n, i, n.contact_path(p, i))
}

/// [port, K3] A query as `Query::next` leaves it: the same query, its candidates the same or timed out; [K7-2] its paths
/// moved.
#[verifier::prophetic]
pub(crate) open spec fn stepped(o: Query, n: Query) -> bool {
    &&& n.wf() && n.keeps(&o)
    &&& n.cands().dom() == o.cands().dom()
    &&& forall|x: spec::PeerId| #[trigger] n.cands().contains_key(x) ==> n.cands()[x] == o.cands()[x]
            || (o.cands()[x] == spec::Cand::Waiting && n.cands()[x] == spec::Cand::Unresponsive)
    &&& paths_after(o, n, None) // [port, K7-2]
    &&& n.is_disjoint() ==> n.cands() == o.cands() // [port, K7-2] the union view: the outcomes of the requests
}

/// [port, K3] `stepped`, and not finished by the step (a query `Query::next` finishes is returned as finished).
#[verifier::prophetic]
pub(crate) open spec fn advanced(o: Query, n: Query) -> bool {
    &&& stepped(o, n)
    &&& n.spec_finished() == o.spec_finished()
    &&& n.emitted() == o.emitted() // [port, K3-5]
}

/// [port, K3] A query as `Query::next` leaves it when it returns peer `p`: advanced, and `p` contacted (a lookup's
/// candidate not contacted before, now waited on; a publication's target).
#[verifier::prophetic]
pub(crate) open spec fn contacted(o: Query, n: Query, p: PeerId) -> bool {
    &&& n.wf() && n.keeps(&o)
    &&& !o.spec_finished() && !n.spec_finished()
    &&& n.cands().dom() == o.cands().dom()
    &&& forall|x: spec::PeerId| #[trigger] n.cands().contains_key(x) && x != peer_rank(p) ==> n.cands()[x] == o.cands()[x]
            || (o.cands()[x] == spec::Cand::Waiting && n.cands()[x] == spec::Cand::Unresponsive)
    &&& n.looks_up() ==> o.cands().contains_key(peer_rank(p)) && o.cands()[peer_rank(p)] == spec::Cand::NotContacted
            && n.cands()[peer_rank(p)] == spec::Cand::Waiting
    &&& paths_after(o, n, Some(p)) // [port, K7-2]
    &&& n.is_disjoint() ==> n.cands() == o.cands().insert(peer_rank(p), spec::Cand::Waiting)
    &&& !n.looks_up() ==> n.members().contains(p)
    &&& !n.looks_up() ==> !o.emitted().contains(p) && n.emitted() == o.emitted().insert(p) // [port, K3-5]
    &&& n.looks_up() ==> n.emitted() == o.emitted() // [port, K3-5]
}

impl QueryPool {
    /// Polls the pool to advance the queries.
    #[verifier::deprecated_postcondition_mut_ref_style(false)] // [port, K3]
    pub(crate) fn poll(&mut self, now: Instant) -> (r: QueryPoolState<'_>)
        requires old(self).wf(), crate::ports::kad::shims::web_time::clock_reading(now), // [port, K3] contract
        ensures
            final(self).spec_next_id() == old(self).spec_next_id(), final(self).spec_config() == old(self).spec_config(),
            match r {
                // a query returned a peer to contact; the pool holds what the caller leaves in the query
                QueryPoolState::Waiting(Some((q, p))) => {
                    &&& old(self).pool().contains_key(q.spec_id()) && contacted(old(self).pool()[q.spec_id()], *q, p)
                    &&& final(self).pool().dom() == old(self).pool().dom()
                    &&& final(self).pool()[q.spec_id()] == *final(q)
                    &&& forall|id: QueryId| #[trigger] old(self).pool().contains_key(id) && id != q.spec_id()
                            ==> advanced(old(self).pool()[id], final(self).pool()[id])
                },
                // a query finished, or timed out, and is removed
                QueryPoolState::Finished(q) | QueryPoolState::Timeout(q) => {
                    &&& final(self).wf()
                    &&& old(self).pool().contains_key(q.spec_id()) && stepped(old(self).pool()[q.spec_id()], q)
                    &&& (r is Timeout ==> advanced(old(self).pool()[q.spec_id()], q) && !q.spec_finished())
                    &&& final(self).pool().dom() == old(self).pool().dom().remove(q.spec_id())
                    &&& forall|id: QueryId| #[trigger] final(self).pool().contains_key(id)
                            ==> advanced(old(self).pool()[id], final(self).pool()[id])
                    &&& (r is Finished ==> q.spec_finished() && (q.looks_up() && !q.is_disjoint() && !old(self).pool()[q.spec_id()].spec_finished()
                            ==> crate::protocol::Kademlia::lookup_defs::ready(q.cands(), q.spec_num_results(),
                                crate::ports::kad::surface::views::key_of_kb(q.spec_target()))))
                },
                // nothing to report: every query advanced
                _ => {
                    &&& final(self).wf()
                    &&& final(self).pool().dom() == old(self).pool().dom()
                    &&& forall|id: QueryId| #[trigger] old(self).pool().contains_key(id)
                            ==> advanced(old(self).pool()[id], final(self).pool()[id])
                    &&& (r is Idle ==> old(self).pool().dom().is_empty())
                },
            },
    {
        let mut finished = None;
        let mut timeout = None;
        let mut waiting = None;

        // [port, K3, T3] `for (&query_id, query) in self.queries.iter_mut()` -> a loop over the same iterator's entries
        // (`iter_mut`, through the trusted forward `hash_iter_mut`: std's iterator, its loans and their prophecy). [perf,
        // P-K2] The K3 cut collected the keys first (`hash_keys`) and looked each up (`get_mut`): a pass over the map, an
        // allocation and a hash lookup per query on every call; the iterator stops at the first query with something to
        // report, as the original's. The proof follows the pool through a ghost copy (`cur`) while it is lent.
        proof { // [port, K7-2, I] the queries not visited yet have advanced (with their paths)
            self.lemma_wf_ids();
            assert forall|id: QueryId| #[trigger] old(self).pool().contains_key(id)
                implies advanced(old(self).pool()[id], self.pool()[id]) by { self.pool()[id].lemma_advanced_refl(); }
        }
        let ghost orig = self.queries@;
        let mut it = crate::ports::kad::shims::std_specs::hash_iter_mut(&mut self.queries); // [perf, P-K2]
        let ghost ids = it.remaining();
        let ghost fin = it.fin();
        let ghost mut cur = orig;
        let ghost mut k: int = 0;
        #[verifier::loop_isolation(false)] // [perf, P-K2] the loan's prophecy, from before the loop, holds throughout
        #[verifier::allow_complex_invariants]
        loop
            invariant_except_break
                finished is None && timeout is None && waiting is None,
                forall|id: QueryId| #[trigger] orig.contains_key(id) ==> advanced(orig[id], cur[id]),
            invariant
                0 <= k <= ids.len(), ids.to_set() == orig.dom(), ids.no_duplicates(),
                // [perf, P-K2] the walk: the queries still to come, the ones lent so far ended as `cur` has them, the
                // others as they were
                it.orig() == orig, it.fin() == fin, it.remaining() == ids.skip(k), fin.dom() == orig.dom(),
                forall|j: int| 0 <= j < k ==> fin[#[trigger] ids[j]] == cur[ids[j]],
                forall|j: int| k <= j < ids.len() ==> cur[#[trigger] ids[j]] == orig[ids[j]],
                self.next_id == old(self).next_id, self.config == old(self).config,
                orig == old(self).pool(), cur.dom() == orig.dom(),
                forall|id: QueryId| #[trigger] orig.contains_key(id) ==> cur[id].spec_id() == id,
                forall|id: QueryId| #[trigger] orig.contains_key(id) ==> id.0 < self.next_id,
                crate::ports::kad::shims::web_time::clock_reading(now),
            ensures
                forall|id: QueryId| #[trigger] orig.contains_key(id) && !(waiting matches Some((qid, _)) && qid == id)
                    && !(finished matches Some(qid) && qid == id)
                    ==> advanced(orig[id], cur[id]),
                // at most one outcome, and the query it names
                waiting matches Some((qid, p)) ==> finished is None && timeout is None && orig.contains_key(qid)
                    && contacted(orig[qid], cur[qid], p),
                finished matches Some(qid) ==> waiting is None && timeout is None && orig.contains_key(qid)
                    && stepped(orig[qid], cur[qid]) && cur[qid].spec_finished()
                    && (cur[qid].looks_up() && !cur[qid].is_disjoint() && !orig[qid].spec_finished()
                        ==> crate::protocol::Kademlia::lookup_defs::ready(cur[qid].cands(), cur[qid].spec_num_results(),
                            crate::ports::kad::surface::views::key_of_kb(cur[qid].spec_target()))),
                timeout matches Some(qid) ==> waiting is None && finished is None && orig.contains_key(qid)
                    && !cur[qid].spec_finished(),
            decreases ids.len() - k,
        {
            let ghost before = cur;
            let ghost j0 = k;
            let (qid_ref, query) = match it.next() {
                Some(e) => e,
                None => break,
            };
            let query_id = *qid_ref;
            proof {
                assert(ids.skip(j0)[0] == ids[j0]);
                assert(ids.skip(j0).drop_first() =~= ids.skip(j0 + 1));
                k = k + 1;
                assert(ids.to_set().contains(query_id));
                assert forall|j: int| 0 <= j < j0 implies #[trigger] ids[j] != query_id by {}
                assert forall|j: int| j0 < j < ids.len() implies #[trigger] ids[j] != query_id by {}
            }
            let ghost q0 = *query;
            proof { assert(orig.contains_key(query_id) && before.contains_key(query_id)); assert(q0 == orig[query_id]); }
            query.stats.start = query.stats.start.or(Some(now));
            proof { assert(query.spec_finished() == q0.spec_finished() && query.looks_up() == q0.looks_up()); }
            let ghost q1 = *query; // [port, K7-2, I]
            match query.next(now) {
                PeersIterState::Finished => {
                    proof {
                        assert(query.spec_finished());
                        Query::lemma_after_frame(q1, q0, *query, *query, None); // [port, K7-2]
                        cur = before.insert(query_id, *query); assert(cur.dom() =~= orig.dom()); // [perf, P-K2]
                    }
                    finished = Some(query_id);
                    break;
                }
                PeersIterState::Waiting(Some(peer_id)) => {
                    // [port, K3, T9-call] `peer_id.into_owned()` -> the forward `cow_peer_owned`
                    let peer = crate::ports::kad::shims::std_specs::cow_peer_owned(peer_id);
                    proof {
                        Query::lemma_after_frame(q1, q0, *query, *query, Some(peer)); // [port, K7-2]
                        cur = before.insert(query_id, *query); assert(cur.dom() =~= orig.dom()); // [perf, P-K2]
                    }
                    waiting = Some((query_id, peer));
                    break;
                }
                PeersIterState::Waiting(None) | PeersIterState::WaitingAtCapacity => {
                    proof {
                        assert(!query.spec_finished());
                        Query::lemma_after_frame(q1, q0, *query, *query, None); // [port, K7-2]
                        cur = before.insert(query_id, *query); assert(cur.dom() =~= orig.dom()); // [perf, P-K2]
                    }
                    let elapsed = now - query.stats.start.unwrap_or(now);
                    if elapsed >= self.config.timeout {
                        timeout = Some(query_id);
                        break;
                    }
                }
            }
        }
        it.finish(); // [perf, P-K2] the walk ends here
        proof {
            crate::ports::kad::shims::std_specs::lemma_walk_ended(ids, orig, fin, cur, k);
            assert(self.pool() == cur);
        }

        if let Some((query_id, peer_id)) = waiting {
            let query = match self.queries.get_mut(&query_id) { Some(q) => q, None => abort("s.a.") }; // [port, K3] `.expect("s.a.")` -> a `match` whose `None` arm aborts
            return QueryPoolState::Waiting(Some((query, peer_id)));
        }

        if let Some(query_id) = finished {
            let mut query = match self.queries.remove(&query_id) { Some(q) => q, None => abort("s.a.") }; // [port, K3] `.expect`
            let ghost qe = query; // [port, K7-2, I]
            query.stats.end = Some(now);
            proof { Query::lemma_after_frame(old(self).pool()[query_id], old(self).pool()[query_id], qe, query, None); } // [port, K7-2]
            return QueryPoolState::Finished(query);
        }

        if let Some(query_id) = timeout {
            let mut query = match self.queries.remove(&query_id) { Some(q) => q, None => abort("s.a.") }; // [port, K3] `.expect`
            let ghost qe = query; // [port, K7-2, I]
            query.stats.end = Some(now);
            proof { Query::lemma_after_frame(old(self).pool()[query_id], old(self).pool()[query_id], qe, query, None); } // [port, K7-2]
            return QueryPoolState::Timeout(query);
        }

        if self.queries.is_empty() {
            QueryPoolState::Idle
        } else {
            QueryPoolState::Waiting(None)
        }
    }
}
} // verus! [port, K3]

/// Unique identifier for an active query.
verus! { // [port, K2]
#[derive(Debug, Copy, Clone, Hash, PartialEq, Eq, Structural)] // [port, K3, T9-derive] Structural: exec `==` visible to specs
pub struct QueryId(usize);

/// [fix, KAD-02] What the handler carries with a request and hands back with its outcome: the query and the phase of
/// the query that sent it. The public query identifier survives a query's continuations (a bootstrap's phases, a
/// publication's two phases); the phase does not, so the outcome of a request of an ended phase is told apart.
#[derive(Debug, Copy, Clone, Hash, PartialEq, Eq, Structural)]
pub struct QueryPhaseId {
    pub(crate) query: QueryId,
    pub(crate) phase: usize,
}

impl QueryId {
    /// [port, K3] The identifier as a number.
    pub closed spec fn idx(&self) -> nat { self.0 as nat }

    /// [port, K3-5] Distinct identifiers have distinct numbers.
    pub proof fn lemma_idx_injective(a: QueryId, b: QueryId)
        ensures a.idx() == b.idx() ==> a == b,
    {
    }
}
} // verus! [port, K2]

impl std::fmt::Display for QueryId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.0)
    }
}

/// The configuration for queries in a `QueryPool`.
verus! { // [port, K2]
#[derive(Debug, Clone)]
pub(crate) struct QueryConfig {
    /// Timeout of a single query.
    ///
    /// See [`crate::ports::kad::behaviour::Config::set_query_timeout`] for details.
    pub(crate) timeout: Duration,
    /// The replication factor to use.
    ///
    /// See [`crate::ports::kad::behaviour::Config::set_replication_factor`] for details.
    pub(crate) replication_factor: NonZeroUsize,
    /// Allowed level of parallelism for iterative queries.
    ///
    /// See [`crate::ports::kad::behaviour::Config::set_parallelism`] for details.
    pub(crate) parallelism: NonZeroUsize,
    /// Whether to use disjoint paths on iterative lookups.
    ///
    /// See [`crate::ports::kad::behaviour::Config::disjoint_query_paths`] for details.
    pub(crate) disjoint_query_paths: bool,
}
} // verus! [port, K2]

impl Default for QueryConfig {
    fn default() -> Self {
        QueryConfig {
            timeout: Duration::from_secs(60),
            replication_factor: NonZeroUsize::new(K_VALUE.get()).expect("K_VALUE > 0"),
            parallelism: ALPHA_VALUE,
            disjoint_query_paths: false,
        }
    }
}

verus! { // [port, K3] the query and its peers, visible to the verifier
/// A query in a `QueryPool`.
pub(crate) struct Query {
    /// The unique ID of the query.
    pub(crate) id: QueryId, // [port, K3, T9-vis] was private: a private field makes the struct opaque to the crate's specs
    /// The peer iterator that drives the query state.
    pub(crate) peers: QueryPeers,
    /// Execution statistics of the query.
    pub(crate) stats: QueryStats,
    /// The query-specific state.
    pub(crate) info: QueryInfo,
    /// A map of pending requests to peers.
    ///
    /// A request is pending if the targeted peer is not currently connected
    /// and these requests are sent as soon as a connection to the peer is established.
    pub(crate) pending_rpcs: SmallVec<[(PeerId, HandlerIn); K_VALUE.get()]>,
    /// [fix, KAD-02] The query's phase: 0 when it starts, one more at each continuation under the same identifier.
    pub(crate) phase: usize,
}

/// The peer iterator that drives the query state,
pub(crate) struct QueryPeers {
    /// Addresses of peers discovered during a query.
    pub(crate) addresses: FnvHashMap<PeerId, SmallVec<[Multiaddr; 8]>>,
    /// The peer iterator that drives the query state.
    pub(crate) peer_iter: QueryPeerIter, // [port, K3-5, T9-vis] was private: the behaviour's loop invariant names it
}

} // verus! [port, K3]

verus! { // [port, K3]
impl QueryPeers {
    /// [port, K3] The lookup's result is `rs`, the closest iterator's (a publication's: unconstrained here); [K7-2] the
    /// disjoint iterator's, its paths' results merged.
    pub(crate) closed spec fn result_is(&self, rs: Seq<spec::PeerId>) -> bool {
        match self.peer_iter { QueryPeerIter::Closest(i) => i.result_is(rs), QueryPeerIter::ClosestDisjoint(d) => d.result_is(rs),
            _ => true }
    }

    /// Consumes the peers iterator, producing a final `Iterator` over the discovered `PeerId`s.
    #[verifier::external_body] // [port, K3] the iterators' results behind `Either`s; trusted for what it states ([K7-2] the
                                // disjoint iterator's `ResultIter`, which merges the paths' results without duplicates)
    pub(crate) fn into_peerids_iter(self) -> (r: impl Iterator<Item = PeerId>)
        ensures // [port, K3] the lookup's result (`into_result`)
            r.obeys_prophetic_iter_laws(), r.produces().all(|p: bool| p),
            self.result_is(r.remaining().map_values(|p: PeerId| peer_rank(p))),
    {
        match self.peer_iter {
            QueryPeerIter::Closest(iter) => Either::Left(Either::Left(iter.into_result())),
            QueryPeerIter::ClosestDisjoint(iter) => Either::Left(Either::Right(iter.into_result())),
            QueryPeerIter::Fixed(iter) => Either::Right(iter.into_result()),
        }
    }

}
} // verus! [port, K3]

impl QueryPeers {
    /// Consumes the peers iterator, producing a final `Iterator` over the discovered `PeerId`s
    /// with their matching `Multiaddr`s.
    pub(crate) fn into_peerinfos_iter(mut self) -> impl Iterator<Item = PeerInfo> {
        match self.peer_iter {
            QueryPeerIter::Closest(iter) => Either::Left(Either::Left(iter.into_result())),
            QueryPeerIter::ClosestDisjoint(iter) => Either::Left(Either::Right(iter.into_result())),
            QueryPeerIter::Fixed(iter) => Either::Right(iter.into_result()),
        }
        .map(move |peer_id| {
            let addrs = self.addresses.remove(&peer_id).unwrap_or_default().to_vec();
            PeerInfo { peer_id, addrs }
        })
    }
}

verus! { // [port, K3]
/// [port, K3, T9-call] `peers.into_peerinfos_iter()` (whose `mut self` the verifier does not take): the lookup's
/// result, each peer with its addresses.
#[verifier::external_body]
pub(crate) fn peerinfos_k3(peers: QueryPeers) -> (r: impl Iterator<Item = PeerInfo>)
    ensures
        r.obeys_prophetic_iter_laws(), r.produces().all(|p: bool| p),
        peers.result_is(r.remaining().map_values(|pi: PeerInfo| peer_rank(pi.peer_id))),
{
    peers.into_peerinfos_iter()
}

impl Query {
    /// [port, K3] A lookup's result is the spec's `closest_set` over its candidates, without duplicates.
    pub(crate) proof fn lemma_peers_result(&self, rs: Seq<spec::PeerId>)
        requires self.wf(), self.looks_up(), !self.is_disjoint(), self.peers.result_is(rs), // [port, K7-2] the union: below
        ensures
            rs.no_duplicates(),
            crate::protocol::Kademlia::lookup_defs::closest_set(self.cands(), self.spec_num_results(),
                crate::ports::kad::surface::views::key_of_kb(self.spec_target()), rs.to_set()),
    {
        if let QueryPeerIter::Closest(i) = self.peers.peer_iter { i.lemma_result(rs); }
    }

    /// [port, K7-2] A disjoint lookup's result is the spec's `paths_result` over its paths, without duplicates.
    pub(crate) proof fn lemma_paths_result(&self, rs: Seq<spec::PeerId>)
        requires self.wf(), self.is_disjoint(), self.peers.result_is(rs),
        ensures
            rs.no_duplicates(),
            forall|p: spec::PeerId| #[trigger] rs.to_set().contains(p) <==> exists|i: int| 0 <= i < self.npaths()
                && crate::protocol::Kademlia::lookup_defs::in_closest(#[trigger] self.path_cands(i), self.spec_num_results(),
                    crate::ports::kad::surface::views::key_of_kb(self.spec_target()), p),
    {
        if let QueryPeerIter::ClosestDisjoint(d) = self.peers.peer_iter {
            d.lemma_result(rs);
            assert forall|p: spec::PeerId| #[trigger] rs.to_set().contains(p) <==> exists|i: int| 0 <= i < self.npaths()
                && crate::protocol::Kademlia::lookup_defs::in_closest(#[trigger] self.path_cands(i), self.spec_num_results(),
                    crate::ports::kad::surface::views::key_of_kb(self.spec_target()), p) by {
                assert(rs.to_set().contains(p) == rs.contains(p));
                if rs.contains(p) {
                    let i = choose|i: int| 0 <= i < d.npaths() && crate::protocol::Kademlia::lookup_defs::in_closest(#[trigger] d.path(i).cands(),
                        d.path(0).spec_num_results(), crate::ports::kad::surface::views::key_of_kb(d.spec_target()), p);
                    assert(d.path(i).cands() == self.path_cands(i));
                }
                if exists|i: int| 0 <= i < self.npaths() && crate::protocol::Kademlia::lookup_defs::in_closest(
                    #[trigger] self.path_cands(i), self.spec_num_results(), crate::ports::kad::surface::views::key_of_kb(self.spec_target()), p) {
                    let i = choose|i: int| 0 <= i < self.npaths() && crate::protocol::Kademlia::lookup_defs::in_closest(
                        #[trigger] self.path_cands(i), self.spec_num_results(), crate::ports::kad::surface::views::key_of_kb(self.spec_target()), p);
                    assert(d.path(i).cands() == self.path_cands(i));
                }
            }
        }
    }
}
} // verus! [port, K3]

verus! { // [port, K3]
/// The peer selection strategies that can be used by queries.
pub(crate) enum QueryPeerIter { // [port, K3-5, T9-vis] was private: `QueryPeers::peer_iter` is named by the behaviour
    Closest(ClosestPeersIter),
    ClosestDisjoint(ClosestDisjointPeersIter),
    Fixed(FixedPeersIter),
}

impl QueryPeerIter {
    /// [port, K7-2] The disjoint paths' views (`Query`'s read them through the iterator).
    pub(crate) closed spec fn it_disjoint(&self) -> bool { *self matches QueryPeerIter::ClosestDisjoint(_) }
    pub(crate) closed spec fn it_npaths(&self) -> nat {
        match *self { QueryPeerIter::ClosestDisjoint(d) => d.npaths(), _ => 0 }
    }
    pub(crate) closed spec fn it_path_cands(&self, i: int) -> Map<spec::PeerId, spec::Cand> {
        match *self { QueryPeerIter::ClosestDisjoint(d) => d.path(i).cands(), _ => Map::empty() }
    }
    pub(crate) closed spec fn it_path_done(&self, i: int) -> bool {
        match *self { QueryPeerIter::ClosestDisjoint(d) => d.path(i).spec_finished(), _ => false }
    }
    pub(crate) closed spec fn it_owner(&self) -> Map<spec::PeerId, nat> {
        match *self { QueryPeerIter::ClosestDisjoint(d) => d.uowner(), _ => Map::empty() }
    }
    pub(crate) closed spec fn it_contact_path(&self, p: Option<PeerId>, i: int) -> Option<spec::PeerId> {
        match *self { QueryPeerIter::ClosestDisjoint(d) => d.ux(p, i), _ => None }
    }
}
} // verus! [port, K3]

verus! { // [port, K3] the query: its views and the contracts of its peer iterator, lifted

impl Query {
    /// [port, K3] The query's invariant: its iterator's; [K7-2] with disjoint paths, the paths share the target and the
    /// number of results, and the recorded outcomes are consistent (`outcomes_ok`).
    #[verifier::prophetic]
    pub(crate) closed spec fn wf(&self) -> bool {
        match self.peers.peer_iter {
            QueryPeerIter::Closest(i) => i.wf(),
            QueryPeerIter::Fixed(i) => i.wf(),
            QueryPeerIter::ClosestDisjoint(d) => d.wf() && d.outcomes_ok() && d.agree(),
        }
    }

    /// [port, K3] The query looks up (a closest iterator; [K7-2] or disjoint paths) rather than publishes (a fixed one).
    pub(crate) closed spec fn looks_up(&self) -> bool {
        self.peers.peer_iter matches QueryPeerIter::Closest(_) || self.peers.peer_iter matches QueryPeerIter::ClosestDisjoint(_)
    }

    /// [ghost-mirrors] A lookup with disjoint paths is a lookup.
    pub(crate) proof fn lemma_disjoint_looks_up(&self)
        ensures self.is_disjoint() ==> self.looks_up(),
    {
    }

    /// [port, K7-2] The lookup runs disjoint paths. The path views read the iterator only (`QueryPeerIter`'s).
    pub(crate) open spec fn is_disjoint(&self) -> bool { self.peers.peer_iter.it_disjoint() }

    /// [port, K3] The lookup's candidates (none for a publication); [K7-2] with disjoint paths, the union view.
    pub(crate) closed spec fn cands(&self) -> Map<spec::PeerId, spec::Cand> {
        match self.peers.peer_iter { QueryPeerIter::Closest(i) => i.cands(), QueryPeerIter::ClosestDisjoint(d) => d.ucands(),
            _ => Map::empty() }
    }

    /// [port, K7-2] The disjoint paths (none without): their number, each path's candidates and end, the owners.
    pub(crate) open spec fn npaths(&self) -> nat { self.peers.peer_iter.it_npaths() }
    pub(crate) open spec fn path_cands(&self, i: int) -> Map<spec::PeerId, spec::Cand> { self.peers.peer_iter.it_path_cands(i) }
    pub(crate) open spec fn path_done(&self, i: int) -> bool { self.peers.peer_iter.it_path_done(i) }
    pub(crate) open spec fn owner(&self) -> Map<spec::PeerId, nat> { self.peers.peer_iter.it_owner() }

    /// [port, K7-2] The peer `p` (if any) as contacted by path `i`: its rank if `i` owns it.
    pub(crate) open spec fn contact_path(&self, p: Option<PeerId>, i: int) -> Option<spec::PeerId> {
        self.peers.peer_iter.it_contact_path(p, i)
    }

    /// [port, K7-2] `contact_path` read from the owners.
    pub(crate) proof fn lemma_contact_path(&self, p: Option<PeerId>, i: int)
        ensures self.contact_path(p, i) == (if p is Some && self.owner().contains_key(peer_rank(p->Some_0))
            && self.owner()[peer_rank(p->Some_0)] == i { Some(peer_rank(p->Some_0)) } else { None }),
    {
    }

    /// [port, K7-2] The query's path views read its iterator only.
    pub(crate) open spec fn same_paths(&self, o: &Self) -> bool {
        &&& self.is_disjoint() == o.is_disjoint() && self.npaths() == o.npaths() && self.owner() == o.owner()
        &&& forall|i: int| #![trigger self.path_cands(i)] #![trigger self.path_done(i)] 0 <= i < self.npaths()
                ==> self.path_cands(i) == o.path_cands(i) && self.path_done(i) == o.path_done(i)
    }

    /// [port, K3-5] A query's iterator views read its iterator only (not the peers' addresses, not the info).
    pub(crate) proof fn lemma_iter_frame(&self, o: &Self)
        requires self.peers.peer_iter == o.peers.peer_iter, self.id == o.id,
        ensures self.wf() == o.wf(), self.cands() == o.cands(), self.spec_finished() == o.spec_finished(),
            self.looks_up() == o.looks_up(), self.members() == o.members(), self.spec_target() == o.spec_target(),
            self.spec_num_results() == o.spec_num_results(), self.spec_id() == o.spec_id(),
            self.emitted() == o.emitted(), self.same_paths(o),
            self.info == o.info && self.phase == o.phase ==> self.keeps(o), // [fix, KAD-02] the phase too
    {
    }

    /// [port, K3-5] `lemma_iter_frame` when the iterators are the same.
    pub(crate) proof fn lemma_iter_frame_if(&self, o: &Self)
        requires self.id == o.id,
        ensures self.peers.peer_iter == o.peers.peer_iter ==> (self.wf() == o.wf() && self.cands() == o.cands()
            && self.spec_finished() == o.spec_finished() && self.looks_up() == o.looks_up() && self.members() == o.members()
            && self.spec_target() == o.spec_target() && self.spec_num_results() == o.spec_num_results()
            && self.emitted() == o.emitted() && self.same_paths(o)),
    {
    }

    /// [port, K7-2] A disjoint lookup has finished when every path has.
    pub(crate) proof fn lemma_finished_paths(&self)
        ensures self.is_disjoint() ==> (self.spec_finished()
            == forall|i: int| 0 <= i < self.npaths() ==> #[trigger] self.path_done(i)),
    {
        if let QueryPeerIter::ClosestDisjoint(d) = self.peers.peer_iter {
            if d.spec_finished() {
                assert forall|i: int| 0 <= i < self.npaths() implies #[trigger] self.path_done(i) by {
                    assert(d.path(i).spec_finished());
                }
            }
            if forall|i: int| 0 <= i < self.npaths() ==> #[trigger] self.path_done(i) {
                assert forall|i: int| 0 <= i < d.npaths() implies #[trigger] d.path(i).spec_finished() by {
                    assert(self.path_done(i));
                }
            }
        }
    }

    /// [port, K3-5] A query that does not look up has no candidates.
    pub(crate) proof fn lemma_cands_lookup(&self)
        ensures !self.looks_up() ==> self.cands() == Map::<spec::PeerId, spec::Cand>::empty(),
            !self.looks_up() ==> !self.is_disjoint(), // [port, K7-2]
            !self.is_disjoint() ==> self.npaths() == 0 && self.owner() == Map::<spec::PeerId, nat>::empty(),
    {
    }

    /// [port, K3] The publication's targets (none for a lookup).
    pub(crate) closed spec fn members(&self) -> Set<PeerId> {
        match self.peers.peer_iter { QueryPeerIter::Fixed(i) => i.members(), _ => Set::empty() }
    }

    /// [port, K3-5] The targets a publication has emitted (none for a lookup).
    pub(crate) closed spec fn emitted(&self) -> Set<PeerId> {
        match self.peers.peer_iter { QueryPeerIter::Fixed(i) => i.emitted(), _ => Set::empty() }
    }

    /// [port, K3] The iterator has finished.
    pub(crate) closed spec fn spec_finished(&self) -> bool {
        match self.peers.peer_iter {
            QueryPeerIter::Closest(i) => i.spec_finished(),
            QueryPeerIter::Fixed(i) => i.spec_finished(),
            QueryPeerIter::ClosestDisjoint(d) => d.spec_finished(), // [port, K7-2] every path finished
        }
    }

    /// [port, K3] The lookup's target and the number of results it aims at ([K7-2] every path's).
    pub(crate) closed spec fn spec_target(&self) -> KeyBytes {
        match self.peers.peer_iter { QueryPeerIter::Closest(i) => i.spec_target(),
            QueryPeerIter::ClosestDisjoint(d) => d.spec_target(), _ => arbitrary() }
    }
    pub(crate) closed spec fn spec_num_results(&self) -> nat {
        match self.peers.peer_iter { QueryPeerIter::Closest(i) => i.spec_num_results(),
            QueryPeerIter::ClosestDisjoint(d) => d.path(0).spec_num_results(), _ => 0 }
    }

    /// [port, K3] The identifier and the query-specific state.
    pub(crate) open spec fn spec_id(&self) -> QueryId { self.id }
    pub(crate) open spec fn spec_info(&self) -> QueryInfo { self.info }

    /// [port, K3] What a call that informs the iterator keeps.
    pub(crate) open spec fn keeps(&self, o: &Self) -> bool {
        &&& self.spec_id() == o.spec_id() && self.spec_info() == o.spec_info()
        &&& self.spec_phase() == o.spec_phase() // [fix, KAD-02]
        &&& self.looks_up() == o.looks_up() && self.members() == o.members()
        &&& self.is_disjoint() == o.is_disjoint() && self.npaths() == o.npaths() // [port, K7-2]
        &&& self.spec_target() == o.spec_target() && self.spec_num_results() == o.spec_num_results()
    }

    /// [port, K7-2] `paths_after` reads the query before only through its iterator.
    pub(crate) proof fn lemma_after_frame(o1: Query, o2: Query, n1: Query, n2: Query, p: Option<PeerId>)
        requires o1.peers.peer_iter == o2.peers.peer_iter, n1.peers.peer_iter == n2.peers.peer_iter, paths_after(o1, n1, p),
        ensures paths_after(o2, n2, p),
    {
        assert forall|i: int| 0 <= i < n2.npaths() implies #[trigger] path_after(o2, n2, i, n2.contact_path(p, i)) by {
            assert(path_after(o1, n1, i, n1.contact_path(p, i)));
        }
    }

    /// [port, K7-2] A query left as it is has advanced.
    pub(crate) proof fn lemma_advanced_refl(&self)
        requires self.wf(),
        ensures advanced(*self, *self),
    {
        assert forall|i: int| 0 <= i < self.npaths() implies #[trigger] path_after(*self, *self, i, self.contact_path(None, i)) by {
            assert forall|y: spec::PeerId| #[trigger] self.path_cands(i).contains_key(y) implies
                crate::ports::kad::query_log::step_cand(self.path_cands(i)[y], self.path_cands(i)[y],
                    crate::ports::kad::query_log::ucontacted(self.cands(), y), self.cands()[y], None::<spec::PeerId> == Some(y)) by {}
        }
    }

    /// Creates a new query without starting it.
    fn new(id: QueryId, phase: usize, peer_iter: QueryPeerIter, info: QueryInfo) -> (r: Self)
        ensures r.spec_id() == id, r.spec_info() == info, r.peers.peer_iter == peer_iter, // [port, K3] contract
            r.spec_phase() == phase, // [fix, KAD-02]
    {
        Query {
            id,
            phase, // [fix, KAD-02]
            info,
            peers: QueryPeers {
                addresses: Default::default(),
                peer_iter,
            },
            pending_rpcs: SmallVec::default(),
            stats: QueryStats::empty(),
        }
    }

    /// Gets the unique ID of the query.
    pub(crate) fn id(&self) -> (r: QueryId)
        ensures r == self.spec_id(), // [port, K3] contract
    {
        self.id
    }

    /// [fix, KAD-02] The query and its phase, as a request carries them (`QueryPhaseId`).
    pub(crate) fn request_id(&self) -> (r: QueryPhaseId)
        ensures r.query == self.spec_id(), r.phase == self.spec_phase(),
    {
        QueryPhaseId { query: self.id, phase: self.phase }
    }

    /// [fix, KAD-02] The query's phase.
    pub(crate) open spec fn spec_phase(&self) -> usize { self.phase }

    /// [fix, KAD-02] The phase of the query's continuation.
    pub(crate) fn next_phase(&self) -> (r: usize)
        ensures r == self.spec_phase() + 1,
    {
        crate::ports::kad::shims::std_specs::checked_inc_usize(self.phase) // [port, T-A17] aborts instead of wrapping (KG17)
    }

    /// Gets the current execution statistics of the query.
    pub(crate) fn stats(&self) -> &QueryStats {
        &self.stats
    }

    /// Informs the query that the attempt to contact `peer` failed.
    pub(crate) fn on_failure(&mut self, peer: &PeerId)
        requires old(self).wf(), // [port, K3] contract: the candidate, waited for or timed out, fails
        ensures
            self.wf(), self.keeps(old(self)), self.spec_finished() == old(self).spec_finished(),
            self.cands() == old(self).cands()
                || (old(self).cands().contains_key(peer_rank(*peer))
                    && (old(self).cands()[peer_rank(*peer)] == spec::Cand::Waiting
                        || old(self).cands()[peer_rank(*peer)] == spec::Cand::Unresponsive)
                    && self.cands() == old(self).cands().insert(peer_rank(*peer), spec::Cand::Failed)),
            self.emitted() == old(self).emitted(), // [port, K3-5]
            self.cands() != old(self).cands() ==> !old(self).spec_finished() || old(self).is_disjoint(), // [port, K3-4b] a finished query stays ([fix, KAD-10] but a disjoint one records)
            // [port, K7-2] with disjoint paths, the spec's `failed`: every path waiting for the peer fails it
            self.owner() == old(self).owner(), failure_paths(*old(self), *self, peer_rank(*peer)),
    {
        let updated = match &mut self.peers.peer_iter {
            QueryPeerIter::Closest(iter) => iter.on_failure(peer),
            QueryPeerIter::ClosestDisjoint(iter) => { // [port, K7-2] verified
                let ghost d0 = *iter; // [port, K7-2, I]
                let r = iter.on_failure(peer);
                proof {
                    ClosestDisjointPeersIter::lemma_failure_view(d0, *iter, *peer, r);
                    ClosestDisjointPeersIter::lemma_shape(d0, *iter);
                }
                r
            }
            QueryPeerIter::Fixed(iter) => iter.on_failure(peer),
        };
        if updated {
            self.stats.failure = crate::ports::kad::shims::std_specs::checked_inc_u32(self.stats.failure); // [port, T-A17] aborts instead of wrapping (KG17)
        }
    }

    /// Informs the query that the attempt to contact `peer` succeeded,
    /// possibly resulting in new peers that should be incorporated into
    /// the query, if applicable.
    // [port, K3, T13-shell] the body over the collected `new_peers` (the generic shell is below, outside `verus!`)
    pub(crate) fn on_success_collected(&mut self, peer: &PeerId, new_peers: Vec<PeerId>) -> (r: bool)
        requires old(self).wf(), // [port, K3] contract: a lookup learns from the reply of a candidate it waited for
        ensures
            r == takes(*old(self), peer_rank(*peer)), // [fix, KAD-18] whether the query took the reply
            self.wf(), self.keeps(old(self)), self.spec_finished() == old(self).spec_finished(),
            !old(self).looks_up() ==> self.cands() == old(self).cands(),
            self.cands() == old(self).cands()
                || (old(self).cands().contains_key(peer_rank(*peer))
                    && (old(self).cands()[peer_rank(*peer)] == spec::Cand::Waiting
                        || old(self).cands()[peer_rank(*peer)] == spec::Cand::Unresponsive)
                    && self.cands() == crate::ports::kad::query::peers::closest::learn_cands(old(self).cands(),
                        peer_rank(*peer), new_peers@.map_values(|p: PeerId| peer_rank(p)))),
            // [port, K3-5] a lookup that takes the reply (`takes`) learns from it; otherwise nothing changes
            takes(*old(self), peer_rank(*peer)) ==> self.cands() == crate::ports::kad::query::peers::closest::learn_cands(
                old(self).cands(), peer_rank(*peer), new_peers@.map_values(|p: PeerId| peer_rank(p))),
            !takes(*old(self), peer_rank(*peer)) ==> self.cands() == old(self).cands(),
            self.info == old(self).info, self.id == old(self).id,
            self.emitted() == old(self).emitted(),
            // [port, K7-2] with disjoint paths, the spec's `learn`: the owner's path learns the reply, every other path
            // waiting for the peer learns it answered
            self.owner() == old(self).owner(),
            old(self).is_disjoint() && self.cands() != old(self).cands() ==> old(self).owner().contains_key(peer_rank(*peer))
                && old(self).owner()[peer_rank(*peer)] < old(self).npaths(),
            success_paths(*old(self), *self, peer_rank(*peer), new_peers@.map_values(|p: PeerId| peer_rank(p))),
    {
        let ghost cl = new_peers@.map_values(|p: PeerId| peer_rank(p)); // [port, K7-2, I]
        // [fix, KAD-18] whether the query takes the reply: the callers report a reply's record or providers only then
        // (for disjoint paths it is not `updated`, which says whether the owning path took it)
        let mut taken = false;
        let updated = match &mut self.peers.peer_iter {
            QueryPeerIter::Closest(iter) => { // [port, K3, T13-shell]
                let u = iter.on_success_collected(peer, new_peers);
                taken = u; // [fix, KAD-18]
                u
            }
            QueryPeerIter::ClosestDisjoint(iter) => { // [port, K7-2] verified
                taken = iter.awaits(peer); // [fix, KAD-18]
                let ghost d0 = *iter; // [port, K7-2, I]
                let r = iter.on_success_collected(peer, new_peers);
                proof {
                    ClosestDisjointPeersIter::lemma_success_view(d0, *iter, *peer, r, cl);
                    ClosestDisjointPeersIter::lemma_shape(d0, *iter);
                }
                r
            }
            QueryPeerIter::Fixed(iter) => iter.on_success(peer),
        };
        if updated {
            self.stats.success = crate::ports::kad::shims::std_specs::checked_inc_u32(self.stats.success); // [port, T-A17] aborts instead of wrapping (KG17)
        }
        taken // [fix, KAD-18]
    }

    /// Advances the state of the underlying peer iterator.
    fn next(&mut self, now: Instant) -> (r: PeersIterState<'_>)
        requires old(self).wf(), crate::ports::kad::shims::web_time::clock_reading(now), // [port, K3] contract
        ensures
            self.wf(), self.keeps(old(self)),
            (r is Finished) == self.spec_finished(),
            old(self).spec_finished() ==> r is Finished, // a finished query stays finished
            // a lookup: the closest iterator's `next`; [port, K7-2] with disjoint paths, the union view's, every path moved
            self.cands().dom() == old(self).cands().dom(),
            forall|x: spec::PeerId| #[trigger] self.cands().contains_key(x) ==> self.cands()[x] == old(self).cands()[x]
                || (old(self).cands()[x] == spec::Cand::Waiting && self.cands()[x] == spec::Cand::Unresponsive)
                || (contact_of(r) matches Some(p) && x == peer_rank(p)),
            self.looks_up() ==> (r matches PeersIterState::Waiting(Some(c)) ==> (contact_of(r) matches Some(p)
                && old(self).cands().contains_key(peer_rank(p))
                && old(self).cands()[peer_rank(p)] == spec::Cand::NotContacted
                && self.cands()[peer_rank(p)] == spec::Cand::Waiting)),
            paths_after(*old(self), *self, contact_of(r)), // [port, K7-2]
            self.is_disjoint() ==> self.cands() == (match contact_of(r) { // [port, K7-2] the union view: the contact only
                Some(p) => old(self).cands().insert(peer_rank(p), spec::Cand::Waiting), None => old(self).cands() }),
            self.looks_up() && !self.is_disjoint() && (r is Finished) && !old(self).spec_finished() ==>
                crate::protocol::Kademlia::lookup_defs::ready(self.cands(), self.spec_num_results(),
                    crate::ports::kad::surface::views::key_of_kb(self.spec_target())),
            // a publication: a target it was built with
            !self.looks_up() ==> (r matches PeersIterState::Waiting(Some(c)) ==> (c matches std::borrow::Cow::Owned(p)
                && self.members().contains(p))),
            // [port, K3-5] a publication emits each target once
            !self.looks_up() ==> (r matches PeersIterState::Waiting(Some(c)) ==> (c matches std::borrow::Cow::Owned(p)
                && !old(self).emitted().contains(p) && self.emitted() == old(self).emitted().insert(p))),
            (self.looks_up() || !(r matches PeersIterState::Waiting(Some(_)))) ==> self.emitted() == old(self).emitted(),
    {
        let state = match &mut self.peers.peer_iter {
            QueryPeerIter::Closest(iter) => iter.next(now),
            QueryPeerIter::ClosestDisjoint(iter) => iter.next(now), // [port, K7-2] verified
            QueryPeerIter::Fixed(iter) => iter.next(),
        };

        if let PeersIterState::Waiting(Some(_)) = state {
            self.stats.requests = crate::ports::kad::shims::std_specs::checked_inc_u32(self.stats.requests); // [port, T-A17] aborts instead of wrapping (KG17)
        }

        state
    }

    /// Finishes the query prematurely.
    ///
    /// A finished query immediately stops yielding new peers to contact and will be
    /// reported by [`QueryPool::poll`] via [`QueryPoolState::Finished`].
    pub(crate) fn finish(&mut self)
        requires old(self).wf(), // [port, K3] contract
        ensures self.wf(), self.keeps(old(self)), self.spec_finished(), self.cands() == old(self).cands(),
            self.emitted() == old(self).emitted(), // [port, K3-5]
            self.owner() == old(self).owner(), // [port, K7-2] every path finished, its candidates as they were
            forall|i: int| 0 <= i < self.npaths() ==> #[trigger] self.path_done(i) && self.path_cands(i) == old(self).path_cands(i),
    {
        match &mut self.peers.peer_iter {
            QueryPeerIter::Closest(iter) => iter.finish(),
            QueryPeerIter::ClosestDisjoint(iter) => { // [port, K7-2] verified
                let ghost d0 = *iter; // [port, K7-2, I]
                iter.finish();
                proof {
                    ClosestDisjointPeersIter::lemma_finish_view(d0, *iter);
                    ClosestDisjointPeersIter::lemma_shape(d0, *iter);
                }
            }
            QueryPeerIter::Fixed(iter) => iter.finish(),
        }
    }

    /// [port, K3-5, T13-shell] `try_finish(peers)` without disjoint paths (the gate, D5): the iterator finishes and the
    /// call returns `true` (the generic shell is `try_finish`, outside `verus!`).
    pub(crate) fn try_finish_k3(&mut self) -> (r: bool)
        requires old(self).wf(), !old(self).is_disjoint(), // [port, K7-2] only a publication's second phase calls it
        ensures self.wf(), self.keeps(old(self)), self.spec_finished(), self.cands() == old(self).cands(), r,
            self.info == old(self).info, self.id == old(self).id, self.emitted() == old(self).emitted(),
    {
        match &mut self.peers.peer_iter {
            QueryPeerIter::Closest(iter) => {
                iter.finish();
                true
            }
            QueryPeerIter::ClosestDisjoint(iter) => { proof { assert(false); } true } // [port, K7-2] not a disjoint lookup (`requires`)
            QueryPeerIter::Fixed(iter) => {
                iter.finish();
                true
            }
        }
    }

    /// Checks whether the query has finished.
    ///
    /// A finished query is eventually reported by `QueryPool::next()` and
    /// removed from the pool.
    pub(crate) fn is_finished(&self) -> (r: bool)
        requires self.wf(), // [port, K3] contract
        ensures r == self.spec_finished(),
    {
        match &self.peers.peer_iter {
            QueryPeerIter::Closest(iter) => iter.is_finished(),
            QueryPeerIter::ClosestDisjoint(iter) => iter.is_finished(), // [port, K7-2] verified
            QueryPeerIter::Fixed(iter) => iter.is_finished(),
        }
    }
}
} // verus! [port, K3]

impl Query { // [port, K3, T13-shell]
    /// Informs the query that the attempt to contact `peer` succeeded,
    /// possibly resulting in new peers that should be incorporated into
    /// the query, if applicable.
    pub(crate) fn on_success<I>(&mut self, peer: &PeerId, new_peers: I)
    where
        I: IntoIterator<Item = PeerId>,
    {
        let new_peers = new_peers.into_iter().collect::<Vec<_>>();
        self.on_success_collected(peer, new_peers);
    }

    /// Tries to (gracefully) finish the query prematurely, providing the peers
    /// that are no longer of interest for further progress of the query.
    ///
    /// A query may require that in order to finish gracefully a certain subset
    /// of peers must be contacted. E.g. in the case of disjoint query paths a
    /// query may only finish gracefully if every path contacted a peer whose
    /// response permits termination of the query. The given peers are those for
    /// which this is considered to be the case, i.e. for which a termination
    /// condition is satisfied.
    ///
    /// Returns `true` if the query did indeed finish, `false` otherwise. In the
    /// latter case, a new attempt at finishing the query may be made with new
    /// `peers`.
    ///
    /// A finished query immediately stops yielding new peers to contact and
    /// will be reported by [`QueryPool::poll`] via
    /// [`QueryPoolState::Finished`].
    pub(crate) fn try_finish<'a, I>(&mut self, peers: I) -> bool
    where
        I: IntoIterator<Item = &'a PeerId>,
    {
        match &mut self.peers.peer_iter {
            QueryPeerIter::Closest(iter) => {
                iter.finish();
                true
            }
            QueryPeerIter::ClosestDisjoint(iter) => iter.finish_paths(peers),
            QueryPeerIter::Fixed(iter) => {
                iter.finish();
                true
            }
        }
    }
}

/// Execution statistics of a query.
verus! { // [port, K2]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QueryStats {
    requests: u32,
    success: u32,
    failure: u32,
    start: Option<Instant>,
    end: Option<Instant>,
}
} // verus! [port, K2]

verus! { // [port, K2]
impl QueryStats {
    pub fn empty() -> Self {
        QueryStats {
            requests: 0,
            success: 0,
            failure: 0,
            start: None,
            end: None,
        }
    }
}
} // verus! [port, K2]

impl QueryStats {

    /// Gets the total number of requests initiated by the query.
    pub fn num_requests(&self) -> u32 {
        self.requests
    }

    /// Gets the number of successful requests.
    pub fn num_successes(&self) -> u32 {
        self.success
    }

    /// Gets the number of failed requests.
    pub fn num_failures(&self) -> u32 {
        self.failure
    }

    /// Gets the number of pending requests.
    ///
    /// > **Note**: A query can finish while still having pending
    /// > requests, if the termination conditions are already met.
    pub fn num_pending(&self) -> u32 {
        self.requests - (self.success + self.failure)
    }

    /// Gets the duration of the query.
    ///
    /// If the query has not yet finished, the duration is measured from the
    /// start of the query to the current instant.
    ///
    /// If the query did not yet start (i.e. yield the first peer to contact),
    /// `None` is returned.
    pub fn duration(&self) -> Option<Duration> {
        if let Some(s) = self.start {
            if let Some(e) = self.end {
                Some(e - s)
            } else {
                Some(Instant::now() - s)
            }
        } else {
            None
        }
    }

}

verus! { // [port, K3]
impl QueryStats {
    /// Merges these stats with the given stats of another query,
    /// e.g. to accumulate statistics from a multi-phase query.
    ///
    /// Counters are merged cumulatively while the instants for
    /// start and end of the queries are taken as the minimum and
    /// maximum, respectively.
    #[verifier::external_body] // [port, K3] statistics only (no spec state); trusted: the two phases' counters stay below
                                // `u32::MAX` (KG17), and `min`/`max` over `Instant`s
    pub fn merge(self, other: QueryStats) -> Self {
        QueryStats {
            requests: self.requests + other.requests,
            success: self.success + other.success,
            failure: self.failure + other.failure,
            start: match (self.start, other.start) {
                (Some(a), Some(b)) => Some(std::cmp::min(a, b)),
                (a, b) => a.or(b),
            },
            end: std::cmp::max(self.end, other.end),
        }
    }
}
} // verus! [port, K3]
