//! Port of rust-libp2p `protocols/kad/src/query/peers/closest/disjoint.rs` (pinned: third_party/libp2p-kad.lock).
//! Seeded verbatim by scripts/port_seed_kad.py (import re-anchoring and dropping proc-macro
//! attributes only); every further edit is logged in docs/ghost-log/libp2p/port-audit.md.

// Copyright 2020 Parity Technologies (UK) Ltd.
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

use std::{
    collections::HashMap,
    iter::{Cycle, Map, Peekable},
    ops::{Index, IndexMut, Range},
};

use super::*;
use crate::ports::kad::query_log::{moved, ucontacted}; // [port, K7-2]

verus! { // [port, K7-2] the disjoint iterator, verified (coupling.md §16)
/// Wraps around a set of [`ClosestPeersIter`], enforcing a disjoint discovery
/// path per configured parallelism according to the S/Kademlia paper.
pub(crate) struct ClosestDisjointPeersIter {
    target: KeyBytes,

    /// The set of wrapped [`ClosestPeersIter`].
    iters: Vec<ClosestPeersIter>,
    /// Order in which to query the iterators ensuring fairness across
    /// [`ClosestPeersIter::next`] calls.
    // [port, K7-2, T3] `Cycle<Map<Range<usize>, fn(usize) -> IteratorIndex>>` -> the same value in the wrapper
    // `IterOrderK3` (the verifier does not model the adapters)
    iter_order: IterOrderK3,

    /// Mapping of contacted peers by their [`PeerId`] to [`PeerState`]
    /// containing the corresponding iterator indices as well as the response
    /// state.
    ///
    /// Used to track which iterator contacted which peer. See [`PeerState`]
    /// for details.
    contacted_peers: HashMap<PeerId, PeerState>,
    /// [fix, KAD-10, I] The peers learned from replies whose outcome was recorded (the spec's union view learns them
    /// even when the owning path has finished and takes nothing).
    glearned: Ghost<Set<spec::PeerId>>,
}

/// [port, K7-2, T3] `iter_order`'s value: `(0..n).map(IteratorIndex as fn(usize) -> IteratorIndex).cycle()`. Trusted for
/// what it states: a position cycling through `0..n`, from 0.
#[verifier::external_body]
pub(crate) struct IterOrderK3(Cycle<Map<Range<usize>, fn(usize) -> IteratorIndex>>);

impl IterOrderK3 {
    pub(crate) uninterp spec fn n(&self) -> nat;
    pub(crate) uninterp spec fn pos(&self) -> nat;

    #[verifier::external_body]
    fn new(n: usize) -> (r: Self)
        ensures r.n() == n, r.pos() == 0,
    {
        IterOrderK3((0..n).map(IteratorIndex as fn(usize) -> IteratorIndex).cycle())
    }

    /// `iter_order.next().expect("Cycle never ends.")` (a cycle over a non-empty range never ends).
    #[verifier::external_body]
    fn next_k3(&mut self) -> (r: IteratorIndex)
        requires old(self).n() > 0,
        ensures r.0 == old(self).pos(), self.n() == old(self).n(), self.pos() == (old(self).pos() + 1) % old(self).n(),
    {
        self.0.next().expect("Cycle never ends.")
    }
}

broadcast use { // [port, K7-2] the contacted peers' map: its key model and its hasher
    crate::ports::kad::shims::libp2p_identity::axiom_peer_id_key_model,
    vstd::std_specs::hash::axiom_random_state_builds_valid_hashers,
    crate::ports::raftrs::shims::group_get_mut, crate::ports::hash_wf::group_hash_wf, crate::ports::hash_wf::group_tables_wf}; // group_tables_wf: [trusted, Verus 0.2026.12] see ports/hash_wf.rs

/// [port, K7-2, T9-call] `peers.clone()` for a vector of keys (`Copy`): the same keys.
#[verifier::external_body]
fn keys_clone_k3(peers: &Vec<Key<PeerId>>) -> (r: Vec<Key<PeerId>>)
    ensures r@ == peers@,
{
    peers.clone()
}

/// [port, K7-2] A path's candidates after the outcome `o` of a request to `x` reached it: changed if the path has not
/// finished and waits for `x` (the spec's `path_outcome`).
pub(crate) open spec fn cands_outcome(c: vstd::map::Map<spec::PeerId, spec::Cand>, fin: bool, x: spec::PeerId, o: spec::Cand)
    -> vstd::map::Map<spec::PeerId, spec::Cand>
{
    if !fin && c.contains_key(x) && (c[x] == spec::Cand::Waiting || c[x] == spec::Cand::Unresponsive) { c.insert(x, o) } else { c }
}

/// [port, K7-2] Distinct peers have distinct ranks (KG1).
pub(crate) proof fn lemma_rank_inj(p: PeerId, q: PeerId)
    ensures peer_rank(p) == peer_rank(q) ==> p == q,
{
    crate::ports::kad::surface::views::axiom_views_injective(peer_bytes(p), peer_bytes(q));
    crate::ports::kad::shims::libp2p_identity::axiom_peer_bytes_injective(p, q);
}

/// [port, K7-2] A response state as the spec's candidate state (the spec's union view of a contacted peer).
pub(crate) open spec fn resp_cand(r: ResponseState) -> spec::Cand {
    match r { ResponseState::Waiting => spec::Cand::Waiting, ResponseState::Succeeded => spec::Cand::Succeeded,
        ResponseState::Failed => spec::Cand::Failed }
}


/// [port, K7-2] One candidate of a path across `next` (defined with the queries' segments, which log it).
pub(crate) use crate::ports::kad::query_log::step_cand;

/// [port, K7-2] Path `n` is path `o` after `next`, the contacted peers those of `d` (`x`: the peer this path contacted).
pub(crate) open spec fn path_stepped(o: ClosestPeersIter, n: ClosestPeersIter, d: ClosestDisjointPeersIter, x: Option<spec::PeerId>) -> bool {
    &&& n.wf() && n.spec_target() == o.spec_target() && n.spec_num_results() == o.spec_num_results()
    &&& n.cands().dom() == o.cands().dom()
    &&& o.spec_finished() ==> n.spec_finished() && n.cands() == o.cands()
    &&& forall|y: spec::PeerId| #[trigger] n.cands().contains_key(y) ==> step_cand(o.cands()[y], n.cands()[y],
            d.rank_contacted(y), d.rank_cache(y), x == Some(y))
    &&& (n.spec_finished() && !o.spec_finished()) ==> crate::protocol::Kademlia::lookup_defs::ready(n.cands(),
            n.spec_num_results(), crate::ports::kad::surface::views::key_of_kb(n.spec_target()))
}

/// [port, K7-2] The peer `next` handed out, if any.
pub(crate) open spec fn contact_of(r: PeersIterState) -> Option<PeerId> {
    match r { PeersIterState::Waiting(Some(std::borrow::Cow::Owned(q))) => Some(q),
        PeersIterState::Waiting(Some(std::borrow::Cow::Borrowed(q))) => Some(*q), _ => None }
}

/// [port, K7-2] The `j`-th position of a cycle over `0..n` started at `p0`.
pub(crate) open spec fn cyc(p0: nat, n: nat, j: nat) -> nat { (p0 + j) % n }

/// [port, K7-2] `n` consecutive positions of a cycle over `0..n` are distinct.
proof fn lemma_cycle_distinct(p0: nat, n: nat, j1: nat, j2: nat)
    requires n > 0, p0 < n, j1 < n, j2 < n, j1 != j2,
    ensures (p0 + j1) % n != (p0 + j2) % n,
{
    assert((p0 + j1) % n == if p0 + j1 < n { p0 + j1 } else { (p0 + j1 - n) as nat }) by (nonlinear_arith)
        requires p0 < n, j1 < n, n > 0;
    assert((p0 + j2) % n == if p0 + j2 < n { p0 + j2 } else { (p0 + j2 - n) as nat }) by (nonlinear_arith)
        requires p0 < n, j2 < n, n > 0;
}

/// [port, K7-2] ... and cover `0..n`.
proof fn lemma_cycle_cover(p0: nat, n: nat, i: nat) -> (j: nat)
    requires n > 0, p0 < n, i < n,
    ensures j < n, (p0 + j) % n == i,
{
    let j: nat = if i >= p0 { (i - p0) as nat } else { (i + n - p0) as nat };
    assert((p0 + j) % n == i) by (nonlinear_arith)
        requires p0 < n, i < n, n > 0, j == (if i >= p0 { (i - p0) as nat } else { (i + n - p0) as nat });
    j
}

/// [port, K7-2] A path's step that yields no peer (the closest iterator's `next` contract) keeps `path_stepped`.
proof fn lemma_step_compose(d: ClosestDisjointPeersIter, o: ClosestPeersIter, m: ClosestPeersIter, n: ClosestPeersIter)
    requires
        path_stepped(o, m, d, None),
        n.wf(), n.spec_target() == m.spec_target(), n.spec_num_results() == m.spec_num_results(),
        n.cands().dom() == m.cands().dom(),
        forall|y: spec::PeerId| #[trigger] n.cands().contains_key(y) ==> n.cands()[y] == m.cands()[y]
            || (m.cands()[y] == spec::Cand::Waiting && n.cands()[y] == spec::Cand::Unresponsive),
        m.spec_finished() ==> n.spec_finished() && n.cands() == m.cands(),
        (n.spec_finished() && !m.spec_finished()) ==> crate::protocol::Kademlia::lookup_defs::ready(n.cands(),
            n.spec_num_results(), crate::ports::kad::surface::views::key_of_kb(n.spec_target())),
    ensures path_stepped(o, n, d, None),
{
    assert forall|y: spec::PeerId| #[trigger] n.cands().contains_key(y) implies step_cand(o.cands()[y], n.cands()[y],
        d.rank_contacted(y), d.rank_cache(y), None == Some(y)) by {
        assert(m.cands().contains_key(y));
    }
}

/// [port, K7-2] A path yields a peer another path contacted and takes its recorded outcome (or waits for it).
proof fn lemma_join_compose(d: ClosestDisjointPeersIter, o: ClosestPeersIter, b: ClosestPeersIter, m: ClosestPeersIter,
    n: ClosestPeersIter, y: spec::PeerId)
    requires
        path_stepped(o, b, d, None), !b.spec_finished(), !m.spec_finished(),
        d.rank_contacted(y),
        m.wf(), m.spec_target() == b.spec_target(), m.spec_num_results() == b.spec_num_results(),
        m.cands().dom() == b.cands().dom(),
        b.cands().contains_key(y) && b.cands()[y] == spec::Cand::NotContacted && m.cands()[y] == spec::Cand::Waiting,
        forall|z: spec::PeerId| #[trigger] m.cands().contains_key(z) && z != y ==> m.cands()[z] == b.cands()[z]
            || (b.cands()[z] == spec::Cand::Waiting && m.cands()[z] == spec::Cand::Unresponsive),
        n.wf(), n.spec_target() == m.spec_target(), n.spec_num_results() == m.spec_num_results(), !n.spec_finished(),
        n.cands() == m.cands().insert(y, crate::protocol::Kademlia::node::joined(d.rank_cache(y))),
    ensures path_stepped(o, n, d, None),
{
    assert forall|z: spec::PeerId| #[trigger] n.cands().contains_key(z) implies step_cand(o.cands()[z], n.cands()[z],
        d.rank_contacted(z), d.rank_cache(z), None == Some(z)) by {
        assert(b.cands().contains_key(z));
        if z == y {
            assert(step_cand(o.cands()[y], b.cands()[y], d.rank_contacted(y), d.rank_cache(y), false));
            assert(o.cands()[y] == spec::Cand::NotContacted);
        }
    }
    assert(n.cands().dom() =~= o.cands().dom());
}

/// [port, K7-2] A path yields a peer no path contacted: it contacts it.
proof fn lemma_contact_compose(d: ClosestDisjointPeersIter, o: ClosestPeersIter, b: ClosestPeersIter, m: ClosestPeersIter,
    y: spec::PeerId)
    requires
        path_stepped(o, b, d, None), !b.spec_finished(), !m.spec_finished(), !d.rank_contacted(y),
        m.wf(), m.spec_target() == b.spec_target(), m.spec_num_results() == b.spec_num_results(),
        m.cands().dom() == b.cands().dom(),
        b.cands().contains_key(y) && b.cands()[y] == spec::Cand::NotContacted && m.cands()[y] == spec::Cand::Waiting,
        forall|z: spec::PeerId| #[trigger] m.cands().contains_key(z) && z != y ==> m.cands()[z] == b.cands()[z]
            || (b.cands()[z] == spec::Cand::Waiting && m.cands()[z] == spec::Cand::Unresponsive),
    ensures path_stepped(o, m, d, Some(y)),
{
    assert forall|z: spec::PeerId| #[trigger] m.cands().contains_key(z) implies step_cand(o.cands()[z], m.cands()[z],
        d.rank_contacted(z), d.rank_cache(z), Some(y) == Some(z)) by {
        assert(b.cands().contains_key(z));
        if z == y {
            assert(step_cand(o.cands()[y], b.cands()[y], d.rank_contacted(y), d.rank_cache(y), false));
        } else {
            assert(step_cand(o.cands()[z], b.cands()[z], d.rank_contacted(z), d.rank_cache(z), false));
        }
    }
}

impl ClosestDisjointPeersIter {
    /// [port, K7-2] The iterator's invariant: its paths', one cycle position per path, owners among the paths.
    pub(crate) closed spec fn wf(&self) -> bool {
        &&& self.iters@.len() >= 1 && self.iter_order.n() == self.iters@.len() && self.iter_order.pos() < self.iters@.len()
        &&& forall|i: int| 0 <= i < self.iters@.len() ==> (#[trigger] self.iters@[i]).wf()
        &&& forall|p: PeerId| #[trigger] self.contacted_peers@.contains_key(p)
                ==> (self.contacted_peers@[p].initiated_by.0 as int) < self.iters@.len()
    }
    /// [port, K7-2] The number of paths, each path, and the contacted peers: owner and outcome.
    pub(crate) closed spec fn npaths(&self) -> nat { self.iters@.len() }
    pub(crate) closed spec fn path(&self, i: int) -> ClosestPeersIter { self.iters@[i] }
    pub(crate) closed spec fn is_contacted(&self, p: PeerId) -> bool { self.contacted_peers@.contains_key(p) }
    pub(crate) closed spec fn owner_of(&self, p: PeerId) -> nat { self.contacted_peers@[p].initiated_by.0 as nat }
    pub(crate) closed spec fn cache_of(&self, p: PeerId) -> spec::Cand { resp_cand(self.contacted_peers@[p].response) }
    pub(crate) closed spec fn spec_target(&self) -> KeyBytes { self.target }

    /// [port, K7-2] Peer rank `y` was contacted by some path, and the outcome recorded for it.
    pub(crate) closed spec fn rank_contacted(&self, y: spec::PeerId) -> bool {
        exists|p: PeerId| #[trigger] self.contacted_peers@.contains_key(p) && peer_rank(p) == y
    }
    pub(crate) closed spec fn rank_cache(&self, y: spec::PeerId) -> spec::Cand {
        resp_cand(self.contacted_peers@[choose|p: PeerId| #[trigger] self.contacted_peers@.contains_key(p) && peer_rank(p) == y].response)
    }
    pub(crate) closed spec fn rank_owner(&self, y: spec::PeerId) -> nat {
        self.contacted_peers@[choose|p: PeerId| #[trigger] self.contacted_peers@.contains_key(p) && peer_rank(p) == y].initiated_by.0 as nat
    }

    /// [port, K7-2] The peer `next` handed out, if path `i` contacted it.
    pub(crate) open spec fn contact_x(&self, r: PeersIterState, i: int) -> Option<spec::PeerId> { self.cx(contact_of(r), i) }
    pub(crate) open spec fn cx(&self, x: Option<PeerId>, i: int) -> Option<spec::PeerId> {
        if x is Some && i == self.owner_of(x->Some_0) as int { Some(peer_rank(x->Some_0)) } else { None }
    }

    /// [port, K7-2] The same, read from the owners view (the spec's `owner`).
    pub(crate) open spec fn ux(&self, x: Option<PeerId>, i: int) -> Option<spec::PeerId> {
        if x is Some && self.uowner().contains_key(peer_rank(x->Some_0)) && self.uowner()[peer_rank(x->Some_0)] == i {
            Some(peer_rank(x->Some_0)) } else { None }
    }

    /// [port, K7-2] A contacted peer is found by its rank (peer identities are injective, KG1).
    pub(crate) proof fn lemma_rank_of(&self, p: PeerId)
        ensures
            self.rank_contacted(peer_rank(p)) == self.is_contacted(p),
            self.is_contacted(p) ==> self.rank_cache(peer_rank(p)) == self.cache_of(p)
                && self.rank_owner(peer_rank(p)) == self.owner_of(p),
    {
        if self.rank_contacted(peer_rank(p)) {
            let q = choose|q: PeerId| #[trigger] self.contacted_peers@.contains_key(q) && peer_rank(q) == peer_rank(p);
            crate::ports::kad::surface::views::axiom_views_injective(peer_bytes(q), peer_bytes(p));
            crate::ports::kad::shims::libp2p_identity::axiom_peer_bytes_injective(q, p);
        }
    }

    /// [port, K7-2] Every path finished.
    pub(crate) open spec fn spec_finished(&self) -> bool {
        forall|i: int| 0 <= i < self.npaths() ==> #[trigger] self.path(i).spec_finished()
    }

    /// [port, K7-2] The ranks of the contacted peers.
    pub(crate) closed spec fn contacted_ranks(&self) -> Set<spec::PeerId> {
        self.contacted_peers@.dom().map(|p: PeerId| peer_rank(p))
    }

    /// [port, K7-2] The contacted peers and the candidates of the first `n` paths.
    pub(crate) closed spec fn udom(&self, n: nat) -> Set<spec::PeerId>
        decreases n,
    {
        if n == 0 { self.contacted_ranks() } else { self.udom((n - 1) as nat).union(self.path(n - 1).cands().dom()) }
    }

    /// [port, K7-2] The spec's union view (coupling.md §16 C1): every peer a path knows or some path contacted, its state
    /// the outcome of the one request to it.
    pub(crate) open spec fn ucands(&self) -> vstd::map::Map<spec::PeerId, spec::Cand> {
        vstd::map::Map::new(self.udom(self.npaths()).union(self.glearned()), |y: spec::PeerId| if self.rank_contacted(y) {
            self.rank_cache(y) } else { spec::Cand::NotContacted })
    }

    /// [fix, KAD-18] Whether the iterator waits for a reply from `peer`: some path contacted it and its outcome is not
    /// recorded yet (the union view's state, `Waiting`).
    pub(crate) fn awaits(&self, peer: &PeerId) -> (r: bool)
        ensures
            r == (self.is_contacted(*peer) && self.cache_of(*peer) == spec::Cand::Waiting),
            r == (self.ucands().contains_key(peer_rank(*peer))
                && crate::protocol::Kademlia::lookup::awaiting(self.ucands()[peer_rank(*peer)])),
    {
        proof {
            self.lemma_rank_of(*peer);
            self.lemma_udom(peer_rank(*peer));
        }
        match self.contacted_peers.get(peer) {
            Some(ps) => if let ResponseState::Waiting = ps.response { true } else { false },
            None => false,
        }
    }

    /// [fix, KAD-10] The peers learned from recorded replies.
    pub(crate) closed spec fn glearned(&self) -> Set<spec::PeerId> { self.glearned@ }

    /// [port, K7-2] The spec's owners: the path whose request reached each contacted peer.
    pub(crate) open spec fn uowner(&self) -> vstd::map::Map<spec::PeerId, nat> {
        vstd::map::Map::new(self.contacted_ranks(), |y: spec::PeerId| self.rank_owner(y))
    }

    /// [port, K7-2] What the union view holds.
    pub(crate) proof fn lemma_udom(&self, y: spec::PeerId)
        ensures
            self.contacted_ranks().contains(y) == self.rank_contacted(y),
            self.udom(self.npaths()).contains(y) == (self.rank_contacted(y)
                || exists|i: int| 0 <= i < self.npaths() && #[trigger] self.path(i).cands().contains_key(y)),
    {
        if self.rank_contacted(y) {
            let p = choose|p: PeerId| #[trigger] self.contacted_peers@.contains_key(p) && peer_rank(p) == y;
            assert(self.contacted_peers@.dom().contains(p));
        }
        if self.contacted_ranks().contains(y) {
            let p = choose|p: PeerId| #[trigger] self.contacted_peers@.dom().contains(p) && peer_rank(p) == y;
            assert(self.contacted_peers@.contains_key(p));
        }
        self.lemma_udom_upto(self.npaths(), y);
    }

    proof fn lemma_udom_upto(&self, n: nat, y: spec::PeerId)
        ensures self.udom(n).contains(y) == (self.contacted_ranks().contains(y)
            || exists|i: int| 0 <= i < n && #[trigger] self.path(i).cands().contains_key(y)),
        decreases n,
    {
        if n > 0 {
            self.lemma_udom_upto((n - 1) as nat, y);
            if exists|i: int| 0 <= i < n && #[trigger] self.path(i).cands().contains_key(y) {
                let i = choose|i: int| 0 <= i < n && #[trigger] self.path(i).cands().contains_key(y);
                if i < n - 1 { assert(0 <= i < n - 1 && self.path(i).cands().contains_key(y)); }
            }
        }
    }

    /// [port, K7-2] The recorded outcomes are consistent: no path that has not finished still waits for a peer whose
    /// outcome is recorded (every path waiting took it; a path that joins later takes it at once); [fix, KAD-10] a peer
    /// whose outcome is not recorded is one its owning path knows and, unless it has finished, still waits for.
    pub(crate) open spec fn outcomes_ok(&self) -> bool { self.recorded_ok() && self.waiting_ok() }

    pub(crate) open spec fn recorded_ok(&self) -> bool {
        forall|p: PeerId| #[trigger] self.is_contacted(p) && self.cache_of(p) != spec::Cand::Waiting ==>
            forall|i: int| 0 <= i < self.npaths() && !(#[trigger] self.path(i)).spec_finished()
                && self.path(i).cands().contains_key(peer_rank(p))
                ==> !crate::protocol::Kademlia::lookup_defs::awaiting_cand(self.path(i).cands()[peer_rank(p)])
    }

    pub(crate) open spec fn waiting_ok(&self) -> bool {
        forall|p: PeerId| #[trigger] self.is_contacted(p) && self.cache_of(p) == spec::Cand::Waiting ==>
            self.path(self.owner_of(p) as int).cands().contains_key(peer_rank(p))
            && (self.path(self.owner_of(p) as int).spec_finished()
                || crate::protocol::Kademlia::lookup_defs::awaiting_cand(self.path(self.owner_of(p) as int).cands()[peer_rank(p)]))
    }

    /// [port, K7-2] The paths share the target and the number of results.
    pub(crate) open spec fn agree(&self) -> bool {
        forall|i: int| 0 <= i < self.npaths() ==> (#[trigger] self.path(i)).spec_target() == self.spec_target()
            && self.path(i).spec_num_results() == self.path(0).spec_num_results()
    }

    /// [port, K7-2] Paths that keep their targets and numbers of results keep agreeing; they finish together as before.
    pub(crate) proof fn lemma_shape(d0: Self, d1: Self)
        requires
            d0.wf(), d0.agree(), d1.npaths() == d0.npaths(), d1.spec_target() == d0.spec_target(),
            forall|i: int| 0 <= i < d1.npaths() ==> (#[trigger] d1.path(i)).spec_target() == d0.path(i).spec_target()
                && d1.path(i).spec_num_results() == d0.path(i).spec_num_results(),
        ensures
            d1.agree(), d1.path(0).spec_num_results() == d0.path(0).spec_num_results(),
            (forall|i: int| 0 <= i < d1.npaths() ==> #[trigger] d1.path(i).spec_finished() == d0.path(i).spec_finished())
                ==> d1.spec_finished() == d0.spec_finished(),
    {
        assert(d1.path(0).spec_num_results() == d0.path(0).spec_num_results());
        assert forall|i: int| 0 <= i < d1.npaths() implies (#[trigger] d1.path(i)).spec_target() == d1.spec_target()
            && d1.path(i).spec_num_results() == d1.path(0).spec_num_results() by {
            assert(d0.path(i).spec_target() == d0.spec_target());
        }
        if forall|i: int| 0 <= i < d1.npaths() ==> #[trigger] d1.path(i).spec_finished() == d0.path(i).spec_finished() {
            if d0.spec_finished() {
                assert forall|i: int| 0 <= i < d1.npaths() implies #[trigger] d1.path(i).spec_finished() by {
                    assert(d0.path(i).spec_finished());
                }
            }
            if d1.spec_finished() {
                assert forall|i: int| 0 <= i < d0.npaths() implies #[trigger] d0.path(i).spec_finished() by {
                    assert(d1.path(i).spec_finished());
                }
            }
        }
    }

    /// [port, K7-2] A fresh iterator (no peer contacted, every path with the same candidates, none contacted) in the
    /// spec's terms: the union view is every path's candidates, no owner, the outcomes trivially consistent.
    pub(crate) proof fn lemma_fresh(d: Self)
        requires
            d.wf(), forall|p: PeerId| !d.is_contacted(p), d.glearned() == Set::<spec::PeerId>::empty(),
            forall|i: int, x: spec::PeerId| 0 <= i < d.npaths() ==> (#[trigger] d.path(i).cands().contains_key(x)
                == d.path(0).cands().contains_key(x)),
            forall|i: int, x: spec::PeerId| 0 <= i < d.npaths() && #[trigger] d.path(i).cands().contains_key(x)
                ==> d.path(i).cands()[x] == spec::Cand::NotContacted,
        ensures
            d.outcomes_ok(), d.uowner() == vstd::map::Map::<spec::PeerId, nat>::empty(),
            forall|i: int| 0 <= i < d.npaths() ==> #[trigger] d.path(i).cands() == d.ucands(),
    {
        assert forall|y: spec::PeerId| !d.rank_contacted(y) by {
            if d.rank_contacted(y) { let p = Self::lemma_rank_witness(d, y); }
        }
        assert forall|y: spec::PeerId| !#[trigger] d.uowner().contains_key(y) by { d.lemma_ucands(y); }
        assert(d.uowner() =~= vstd::map::Map::<spec::PeerId, nat>::empty());
        assert forall|i: int| 0 <= i < d.npaths() implies #[trigger] d.path(i).cands() == d.ucands() by {
            assert forall|y: spec::PeerId| #[trigger] d.path(i).cands().contains_key(y) == d.ucands().contains_key(y)
                && (d.ucands().contains_key(y) ==> d.path(i).cands()[y] == d.ucands()[y]) by {
                d.lemma_ucands(y);
                assert(d.path(i).cands().contains_key(y) == d.path(0).cands().contains_key(y));
                if exists|j: int| 0 <= j < d.npaths() && #[trigger] d.path(j).cands().contains_key(y) {
                    let j = choose|j: int| 0 <= j < d.npaths() && #[trigger] d.path(j).cands().contains_key(y);
                    assert(d.path(j).cands().contains_key(y) == d.path(0).cands().contains_key(y));
                }
            }
            assert(d.path(i).cands() =~= d.ucands());
        }
    }

    /// [port, K7-2] `rr` are the paths' results and `rs` merges them (every peer of some path's result, once).
    pub(crate) open spec fn merged(&self, rr: Seq<Seq<spec::PeerId>>, rs: Seq<spec::PeerId>) -> bool {
        &&& rr.len() == self.npaths()
        &&& forall|i: int| 0 <= i < self.npaths() ==> #[trigger] self.path(i).result_is(rr[i])
        &&& forall|p: spec::PeerId| #[trigger] rs.contains(p) <==> exists|i: int| 0 <= i < self.npaths() && #[trigger] rr[i].contains(p)
    }

    /// [port, K7-2] The lookup's result (`into_result`: a `ResultIter` over the paths' results, closest first): the paths'
    /// results merged, without duplicates.
    pub(crate) open spec fn result_is(&self, rs: Seq<spec::PeerId>) -> bool {
        rs.no_duplicates() && exists|rr: Seq<Seq<spec::PeerId>>| #[trigger] self.merged(rr, rs)
    }

    /// [port, K7-2] The lookup's result is the union of the paths' results (the spec's `paths_result`).
    pub(crate) proof fn lemma_result(&self, rs: Seq<spec::PeerId>)
        requires self.wf(), self.agree(), self.result_is(rs),
        ensures
            rs.no_duplicates(),
            forall|p: spec::PeerId| #[trigger] rs.contains(p) <==> exists|i: int| 0 <= i < self.npaths()
                && crate::protocol::Kademlia::lookup_defs::in_closest(#[trigger] self.path(i).cands(),
                    self.path(0).spec_num_results(), crate::ports::kad::surface::views::key_of_kb(self.spec_target()), p),
    {
        let rr = choose|rr: Seq<Seq<spec::PeerId>>| #[trigger] self.merged(rr, rs);
        let k = self.path(0).spec_num_results();
        let key = crate::ports::kad::surface::views::key_of_kb(self.spec_target());
        assert forall|i: int, p: spec::PeerId| 0 <= i < self.npaths() implies #[trigger] rr[i].contains(p)
            == crate::protocol::Kademlia::lookup_defs::in_closest(self.path(i).cands(), k, key, p) by {
            self.path(i).lemma_result(rr[i]);
            assert(rr[i].contains(p) == rr[i].to_set().contains(p));
        }
        assert forall|p: spec::PeerId| #[trigger] rs.contains(p) <==> exists|i: int| 0 <= i < self.npaths()
            && crate::protocol::Kademlia::lookup_defs::in_closest(#[trigger] self.path(i).cands(), k, key, p) by {
            if rs.contains(p) {
                let i = choose|i: int| 0 <= i < self.npaths() && #[trigger] rr[i].contains(p);
                assert(crate::protocol::Kademlia::lookup_defs::in_closest(self.path(i).cands(), k, key, p));
            }
            if exists|i: int| 0 <= i < self.npaths() && crate::protocol::Kademlia::lookup_defs::in_closest(#[trigger] self.path(i).cands(), k, key, p) {
                let i = choose|i: int| 0 <= i < self.npaths() && crate::protocol::Kademlia::lookup_defs::in_closest(#[trigger] self.path(i).cands(), k, key, p);
                assert(rr[i].contains(p));
            }
        }
    }

    /// [port, K7-2] What the union view holds.
    pub(crate) proof fn lemma_ucands(&self, y: spec::PeerId)
        ensures
            self.ucands().contains_key(y) == (self.rank_contacted(y)
                || (exists|i: int| 0 <= i < self.npaths() && #[trigger] self.path(i).cands().contains_key(y))
                || self.glearned().contains(y)),
            self.ucands().contains_key(y) ==> self.ucands()[y] == (if self.rank_contacted(y) { self.rank_cache(y) }
                else { spec::Cand::NotContacted }),
            self.uowner().contains_key(y) == self.rank_contacted(y),
            self.uowner().contains_key(y) ==> self.uowner()[y] == self.rank_owner(y),
            self.rank_contacted(y) ==> self.rank_cache(y) != spec::Cand::NotContacted,
    {
        self.lemma_udom(y);
    }

    /// [port, K7-2] A contacted peer of rank `y`.
    proof fn lemma_rank_witness(d: Self, y: spec::PeerId) -> (p: PeerId)
        requires d.rank_contacted(y),
        ensures d.is_contacted(p), peer_rank(p) == y, d.rank_cache(y) == d.cache_of(p), d.rank_owner(y) == d.owner_of(p),
    {
        let p = choose|p: PeerId| #[trigger] d.contacted_peers@.contains_key(p) && peer_rank(p) == y;
        d.lemma_rank_of(p);
        p
    }

    /// [port, K7-2] Iterators whose contacted peers agree except for `x` agree on every rank other than `x`'s.
    proof fn lemma_rank_moved(d0: Self, d1: Self, x: PeerId, y: spec::PeerId)
        requires
            forall|p: PeerId| p != x ==> #[trigger] d1.is_contacted(p) == d0.is_contacted(p),
            forall|p: PeerId| p != x && #[trigger] d0.is_contacted(p) ==> d1.owner_of(p) == d0.owner_of(p)
                && d1.cache_of(p) == d0.cache_of(p),
            y != peer_rank(x),
        ensures
            d1.rank_contacted(y) == d0.rank_contacted(y),
            d0.rank_contacted(y) ==> d1.rank_cache(y) == d0.rank_cache(y) && d1.rank_owner(y) == d0.rank_owner(y),
    {
        if d0.rank_contacted(y) { let p = Self::lemma_rank_witness(d0, y); d1.lemma_rank_of(p); }
        if d1.rank_contacted(y) { let p = Self::lemma_rank_witness(d1, y); d0.lemma_rank_of(p); }
    }

    /// [port, K7-2] Iterators with the same contacted peers and owners have the same owners view.
    proof fn lemma_uowner_same(d0: Self, d1: Self, x: PeerId)
        requires
            forall|p: PeerId| #[trigger] d1.is_contacted(p) == d0.is_contacted(p),
            forall|p: PeerId| p != x && #[trigger] d0.is_contacted(p) ==> d1.owner_of(p) == d0.owner_of(p)
                && d1.cache_of(p) == d0.cache_of(p),
            d0.is_contacted(x) ==> d1.owner_of(x) == d0.owner_of(x),
        ensures d1.uowner() == d0.uowner(),
    {
        assert forall|y: spec::PeerId| #[trigger] d1.uowner().contains_key(y) == d0.uowner().contains_key(y)
            && (d1.uowner().contains_key(y) ==> d1.uowner()[y] == d0.uowner()[y]) by {
            d0.lemma_ucands(y);
            d1.lemma_ucands(y);
            if y == peer_rank(x) {
                d0.lemma_rank_of(x);
                d1.lemma_rank_of(x);
            } else {
                Self::lemma_rank_moved(d0, d1, x, y);
            }
        }
        assert(d1.uowner() =~= d0.uowner());
    }

    /// [port, K7-2] Iterators with the same contacted peers (owners, outcomes) and the same candidates per path have the
    /// same union view.
    proof fn lemma_ucands_same(d0: Self, d1: Self, x: PeerId)
        requires
            d1.npaths() == d0.npaths(), d1.glearned() == d0.glearned(),
            forall|i: int| 0 <= i < d0.npaths() ==> (#[trigger] d1.path(i)).cands().dom() == d0.path(i).cands().dom(),
            forall|p: PeerId| #[trigger] d1.is_contacted(p) == d0.is_contacted(p),
            forall|p: PeerId| #[trigger] d0.is_contacted(p) ==> d1.owner_of(p) == d0.owner_of(p) && d1.cache_of(p) == d0.cache_of(p),
        ensures d1.ucands() == d0.ucands(), d1.uowner() == d0.uowner(),
    {
        Self::lemma_uowner_same(d0, d1, x);
        assert forall|y: spec::PeerId| #[trigger] d1.ucands().contains_key(y) == d0.ucands().contains_key(y)
            && (d1.ucands().contains_key(y) ==> d1.ucands()[y] == d0.ucands()[y]) by {
            d0.lemma_ucands(y);
            d1.lemma_ucands(y);
            if y == peer_rank(x) {
                d0.lemma_rank_of(x);
                d1.lemma_rank_of(x);
                if d0.rank_contacted(y) { let p = Self::lemma_rank_witness(d0, y); lemma_rank_inj(p, x); }
                if d1.rank_contacted(y) { let p = Self::lemma_rank_witness(d1, y); lemma_rank_inj(p, x); }
            } else {
                Self::lemma_rank_moved(d0, d1, x, y);
            }
            if exists|i: int| 0 <= i < d0.npaths() && #[trigger] d0.path(i).cands().contains_key(y) {
                let i = choose|i: int| 0 <= i < d0.npaths() && #[trigger] d0.path(i).cands().contains_key(y);
                assert(d1.path(i).cands().contains_key(y));
            }
            if exists|i: int| 0 <= i < d1.npaths() && #[trigger] d1.path(i).cands().contains_key(y) {
                let i = choose|i: int| 0 <= i < d1.npaths() && #[trigger] d1.path(i).cands().contains_key(y);
                assert(d0.path(i).cands().contains_key(y));
            }
        }
        assert(d1.ucands() =~= d0.ucands());
    }

    /// [port, K7-2] `next` in the spec's terms: the union view gains the contacted peer, waited for; each path moved over
    /// the union view before; the outcomes stay consistent.
    pub(crate) proof fn lemma_next_view(d0: Self, d1: Self, x: Option<PeerId>)
        requires
            d0.wf(), d0.outcomes_ok(), d1.wf(), d1.npaths() == d0.npaths(), d1.spec_target() == d0.spec_target(),
            d1.glearned() == d0.glearned(),
            forall|p: PeerId| #[trigger] d1.is_contacted(p) == (d0.is_contacted(p) || x == Some(p)),
            forall|p: PeerId| #[trigger] d0.is_contacted(p) ==> d1.owner_of(p) == d0.owner_of(p) && d1.cache_of(p) == d0.cache_of(p),
            x matches Some(q) ==> !d0.is_contacted(q) && !d0.rank_contacted(peer_rank(q))
                && d1.cache_of(q) == spec::Cand::Waiting && (d1.owner_of(q) as int) < d1.npaths()
                && d0.path(d1.owner_of(q) as int).cands().contains_key(peer_rank(q))
                && d1.path(d1.owner_of(q) as int).cands()[peer_rank(q)] == spec::Cand::Waiting,
            forall|i: int| 0 <= i < d1.npaths() ==> #[trigger] path_stepped(d0.path(i), d1.path(i), d0, d1.cx(x, i)),
        ensures
            d1.outcomes_ok(),
            x is None ==> d1.ucands() == d0.ucands() && d1.uowner() == d0.uowner(),
            x matches Some(q) ==> d0.ucands().contains_key(peer_rank(q))
                && d0.ucands()[peer_rank(q)] == spec::Cand::NotContacted
                && d1.ucands() == d0.ucands().insert(peer_rank(q), spec::Cand::Waiting)
                && !d0.uowner().contains_key(peer_rank(q)) && d1.uowner() == d0.uowner().insert(peer_rank(q), d1.owner_of(q)),
            forall|i: int| 0 <= i < d1.npaths() ==> #[trigger] moved(d0.path(i).cands(), d0.path(i).spec_finished(),
                d1.path(i).cands(), d1.path(i).spec_finished(), d0.ucands(), d1.ux(x, i)),
            forall|i: int| 0 <= i < d1.npaths() ==> (#[trigger] d1.path(i)).spec_target() == d0.path(i).spec_target()
                && d1.path(i).spec_num_results() == d0.path(i).spec_num_results()
                && (d1.path(i).spec_finished() && !d0.path(i).spec_finished() ==> crate::protocol::Kademlia::lookup_defs::ready(
                    d1.path(i).cands(), d1.path(i).spec_num_results(), crate::ports::kad::surface::views::key_of_kb(d1.path(i).spec_target()))),
            d0.agree() ==> d1.agree() && d1.path(0).spec_num_results() == d0.path(0).spec_num_results(),
    {
        assert forall|i: int| 0 <= i < d1.npaths() implies (#[trigger] d1.path(i)).spec_target() == d0.path(i).spec_target()
            && d1.path(i).spec_num_results() == d0.path(i).spec_num_results()
            && (d1.path(i).spec_finished() && !d0.path(i).spec_finished() ==> crate::protocol::Kademlia::lookup_defs::ready(
                d1.path(i).cands(), d1.path(i).spec_num_results(), crate::ports::kad::surface::views::key_of_kb(d1.path(i).spec_target()))) by {
            assert(path_stepped(d0.path(i), d1.path(i), d0, d1.cx(x, i)));
        }
        if d0.agree() { Self::lemma_shape(d0, d1); }
        let xp = match x { Some(q) => q, None => arbitrary() };
        // the outcomes stay consistent: a recorded outcome is an old one, and no path moves off it; [fix, KAD-10] a peer
        // not answered yet keeps its owning path waiting (or finished)
        assert forall|p: PeerId| #[trigger] d1.is_contacted(p) && d1.cache_of(p) == spec::Cand::Waiting implies
            d1.path(d1.owner_of(p) as int).cands().contains_key(peer_rank(p))
            && (d1.path(d1.owner_of(p) as int).spec_finished()
                || crate::protocol::Kademlia::lookup_defs::awaiting_cand(d1.path(d1.owner_of(p) as int).cands()[peer_rank(p)])) by {
            if x == Some(p) {
                let o = d1.owner_of(p) as int;
                assert(path_stepped(d0.path(o), d1.path(o), d0, d1.cx(x, o)));
                assert(d1.path(o).cands().contains_key(peer_rank(p)));
            } else {
                assert(d0.is_contacted(p));
                d0.lemma_rank_of(p);
                let o = d0.owner_of(p) as int;
                assert(path_stepped(d0.path(o), d1.path(o), d0, d1.cx(x, o)));
                assert(d0.path(o).cands().contains_key(peer_rank(p)));
                if let Some(q) = x { lemma_rank_inj(p, q); }
            }
        }
        assert(d1.waiting_ok());
        assert forall|p: PeerId| #[trigger] d1.is_contacted(p) && d1.cache_of(p) != spec::Cand::Waiting implies
            forall|i: int| 0 <= i < d1.npaths() && !(#[trigger] d1.path(i)).spec_finished()
                && d1.path(i).cands().contains_key(peer_rank(p))
                ==> !crate::protocol::Kademlia::lookup_defs::awaiting_cand(d1.path(i).cands()[peer_rank(p)]) by {
            assert(d0.is_contacted(p));
            d0.lemma_rank_of(p);
            assert forall|i: int| 0 <= i < d1.npaths() && !(#[trigger] d1.path(i)).spec_finished()
                && d1.path(i).cands().contains_key(peer_rank(p))
                implies !crate::protocol::Kademlia::lookup_defs::awaiting_cand(d1.path(i).cands()[peer_rank(p)]) by {
                assert(path_stepped(d0.path(i), d1.path(i), d0, d1.cx(x, i)));
                assert(d0.path(i).cands().contains_key(peer_rank(p)));
                if let Some(q) = x { lemma_rank_inj(p, q); }
            }
        }
        assert(d1.recorded_ok());
        // the union view
        if let Some(q) = x {
            let yq = peer_rank(q);
            d0.lemma_ucands(yq);
            d1.lemma_rank_of(q);
            assert(d0.path(d1.owner_of(q) as int).cands().contains_key(yq));
            assert forall|y: spec::PeerId| #[trigger] d1.uowner().contains_key(y) == d0.uowner().insert(yq, d1.owner_of(q)).contains_key(y)
                && (d1.uowner().contains_key(y) ==> d1.uowner()[y] == d0.uowner().insert(yq, d1.owner_of(q))[y]) by {
                d0.lemma_ucands(y);
                d1.lemma_ucands(y);
                if y != yq { Self::lemma_rank_moved(d0, d1, q, y); }
            }
            assert forall|y: spec::PeerId| #[trigger] d1.ucands().contains_key(y) == d0.ucands().insert(yq, spec::Cand::Waiting).contains_key(y)
                && (d1.ucands().contains_key(y) ==> d1.ucands()[y] == d0.ucands().insert(yq, spec::Cand::Waiting)[y]) by {
                d0.lemma_ucands(y);
                d1.lemma_ucands(y);
                if y != yq { Self::lemma_rank_moved(d0, d1, q, y); }
                if exists|i: int| 0 <= i < d0.npaths() && #[trigger] d0.path(i).cands().contains_key(y) {
                    let i = choose|i: int| 0 <= i < d0.npaths() && #[trigger] d0.path(i).cands().contains_key(y);
                    assert(path_stepped(d0.path(i), d1.path(i), d0, d1.cx(x, i)));
                    assert(d1.path(i).cands().contains_key(y));
                }
                if exists|i: int| 0 <= i < d1.npaths() && #[trigger] d1.path(i).cands().contains_key(y) {
                    let i = choose|i: int| 0 <= i < d1.npaths() && #[trigger] d1.path(i).cands().contains_key(y);
                    assert(path_stepped(d0.path(i), d1.path(i), d0, d1.cx(x, i)));
                    assert(d0.path(i).cands().contains_key(y));
                }
            }
            assert(d1.ucands() =~= d0.ucands().insert(yq, spec::Cand::Waiting));
            assert(d1.uowner() =~= d0.uowner().insert(yq, d1.owner_of(q)));
        } else {
            assert forall|i: int| 0 <= i < d0.npaths() implies (#[trigger] d1.path(i)).cands().dom() == d0.path(i).cands().dom() by {
                assert(path_stepped(d0.path(i), d1.path(i), d0, d1.cx(x, i)));
            }
            Self::lemma_ucands_same(d0, d1, xp);
        }
        // each path moved over the union view before
        assert forall|i: int| 0 <= i < d1.npaths() implies #[trigger] moved(d0.path(i).cands(), d0.path(i).spec_finished(),
            d1.path(i).cands(), d1.path(i).spec_finished(), d0.ucands(), d1.ux(x, i)) by {
            assert(path_stepped(d0.path(i), d1.path(i), d0, d1.cx(x, i)));
            if let Some(q) = x { d1.lemma_ucands(peer_rank(q)); d1.lemma_rank_of(q); }
            assert(d1.ux(x, i) == d1.cx(x, i));
            assert forall|y: spec::PeerId| #[trigger] d1.path(i).cands().contains_key(y) implies step_cand(d0.path(i).cands()[y],
                d1.path(i).cands()[y], ucontacted(d0.ucands(), y), d0.ucands()[y], d1.cx(x, i) == Some(y)) by {
                d0.lemma_ucands(y);
                assert(d0.path(i).cands().contains_key(y));
                assert(step_cand(d0.path(i).cands()[y], d1.path(i).cands()[y], d0.rank_contacted(y), d0.rank_cache(y),
                    d1.cx(x, i) == Some(y)));
            }
        }
    }

    /// [port, K7-2] `on_failure` in the spec's terms (the spec's `failed`): if no outcome was recorded (the union view
    /// waits for the peer), the union view and every path waiting for the peer fail it; otherwise nothing changes.
    /// [fix, KAD-10] The outcome is recorded whoever takes it.
    pub(crate) proof fn lemma_failure_view(d0: Self, d1: Self, peer: PeerId, r: bool)
        requires
            d0.wf(), d0.outcomes_ok(), d1.wf(), d1.npaths() == d0.npaths(), d1.glearned() == d0.glearned(),
            forall|p: PeerId| #[trigger] d1.is_contacted(p) == d0.is_contacted(p),
            forall|p: PeerId| #[trigger] d0.is_contacted(p) ==> d1.owner_of(p) == d0.owner_of(p)
                && (p != peer ==> d1.cache_of(p) == d0.cache_of(p)),
            d0.is_contacted(peer) ==> d1.cache_of(peer) == (if d0.cache_of(peer) == spec::Cand::Waiting { spec::Cand::Failed }
                else { d0.cache_of(peer) }),
            r ==> d0.is_contacted(peer),
            d0.is_contacted(peer) ==> r == {
                let ow = d0.path(d0.owner_of(peer) as int);
                !ow.spec_finished() && ow.cands().contains_key(peer_rank(peer))
                    && (ow.cands()[peer_rank(peer)] == spec::Cand::Waiting || ow.cands()[peer_rank(peer)] == spec::Cand::Unresponsive)
            },
            forall|i: int| 0 <= i < d1.npaths() ==> (#[trigger] d1.path(i)).spec_finished() == d0.path(i).spec_finished()
                && d1.path(i).cands() == (if d0.is_contacted(peer) { cands_outcome(d0.path(i).cands(),
                    d0.path(i).spec_finished(), peer_rank(peer), spec::Cand::Failed) } else { d0.path(i).cands() }),
        ensures ({
            let w = d0.is_contacted(peer) && d0.cache_of(peer) == spec::Cand::Waiting;
            &&& d1.outcomes_ok() && d1.uowner() == d0.uowner()
            &&& w ==> d0.ucands().contains_key(peer_rank(peer)) && d0.ucands()[peer_rank(peer)] == spec::Cand::Waiting
                    && d1.ucands() == d0.ucands().insert(peer_rank(peer), spec::Cand::Failed)
            &&& !w ==> d1.ucands() == d0.ucands()
            &&& forall|i: int| 0 <= i < d1.npaths() ==> #[trigger] d1.path(i).cands() == (if w { cands_outcome(d0.path(i).cands(),
                    d0.path(i).spec_finished(), peer_rank(peer), spec::Cand::Failed) } else { d0.path(i).cands() })
        }),
    {
        let w = d0.is_contacted(peer) && d0.cache_of(peer) == spec::Cand::Waiting;
        let yp = peer_rank(peer);
        if r {
            let ow = d0.owner_of(peer) as int;
            assert(d1.path(ow).cands() == d0.path(ow).cands().insert(yp, spec::Cand::Failed));
        }
        Self::lemma_outcome_common(d0, d1, peer, r, spec::Cand::Failed);
        Self::lemma_uowner_same(d0, d1, peer);
        if w {
            d0.lemma_rank_of(peer);
            d1.lemma_rank_of(peer);
            d0.lemma_ucands(yp);
            assert forall|y: spec::PeerId| #[trigger] d1.ucands().contains_key(y) == d0.ucands().contains_key(y)
                && (d1.ucands().contains_key(y) ==> d1.ucands()[y] == d0.ucands().insert(yp, spec::Cand::Failed)[y]) by {
                d0.lemma_ucands(y);
                d1.lemma_ucands(y);
                if y != yp { Self::lemma_rank_moved(d0, d1, peer, y); }
                if exists|i: int| 0 <= i < d0.npaths() && #[trigger] d0.path(i).cands().contains_key(y) {
                    let i = choose|i: int| 0 <= i < d0.npaths() && #[trigger] d0.path(i).cands().contains_key(y);
                    assert(d1.path(i).cands().contains_key(y));
                }
                if exists|i: int| 0 <= i < d1.npaths() && #[trigger] d1.path(i).cands().contains_key(y) {
                    let i = choose|i: int| 0 <= i < d1.npaths() && #[trigger] d1.path(i).cands().contains_key(y);
                    assert(d0.path(i).cands().contains_key(y));
                }
            }
            assert(d1.ucands() =~= d0.ucands().insert(yp, spec::Cand::Failed));
        } else {
            assert forall|i: int| 0 <= i < d0.npaths() implies (#[trigger] d1.path(i)).cands().dom() == d0.path(i).cands().dom() by {}
            Self::lemma_ucands_same(d0, d1, peer);
        }
    }

    /// [port, K7-2] `on_success` in the spec's terms (the spec's `learn`): if no outcome was recorded (the union view
    /// waits for the peer), the owner's path learns the reply unless it has finished, every other path waiting for the
    /// peer learns it answered, and the union view learns the reply; otherwise nothing changes. [fix, KAD-10] The outcome
    /// is recorded, and the reply's peers learned (`glearned`), whoever takes it.
    pub(crate) proof fn lemma_success_view(d0: Self, d1: Self, peer: PeerId, r: bool, cl: Seq<spec::PeerId>)
        requires
            d0.wf(), d0.outcomes_ok(), d1.wf(), d1.npaths() == d0.npaths(),
            forall|p: PeerId| #[trigger] d1.is_contacted(p) == d0.is_contacted(p),
            forall|p: PeerId| #[trigger] d0.is_contacted(p) ==> d1.owner_of(p) == d0.owner_of(p)
                && (p != peer ==> d1.cache_of(p) == d0.cache_of(p)),
            d0.is_contacted(peer) ==> d1.cache_of(peer) == (if d0.cache_of(peer) == spec::Cand::Waiting { spec::Cand::Succeeded }
                else { d0.cache_of(peer) }),
            d1.glearned() == (if d0.is_contacted(peer) && d0.cache_of(peer) == spec::Cand::Waiting { d0.glearned().union(cl.to_set()) }
                else { d0.glearned() }),
            r ==> d0.is_contacted(peer),
            d0.is_contacted(peer) ==> r == {
                let ow = d0.path(d0.owner_of(peer) as int);
                !ow.spec_finished() && ow.cands().contains_key(peer_rank(peer))
                    && (ow.cands()[peer_rank(peer)] == spec::Cand::Waiting || ow.cands()[peer_rank(peer)] == spec::Cand::Unresponsive)
            },
            forall|i: int| 0 <= i < d1.npaths() ==> (#[trigger] d1.path(i)).spec_finished() == d0.path(i).spec_finished()
                && d1.path(i).cands() == (if !d0.is_contacted(peer) { d0.path(i).cands() }
                    else if i == d0.owner_of(peer) as int { if r { learn_cands(d0.path(i).cands(), peer_rank(peer), cl) }
                        else { d0.path(i).cands() } }
                    else { cands_outcome(d0.path(i).cands(), d0.path(i).spec_finished(), peer_rank(peer), spec::Cand::Succeeded) }),
        ensures ({
            let w = d0.is_contacted(peer) && d0.cache_of(peer) == spec::Cand::Waiting;
            let yp = peer_rank(peer);
            let ow = d0.owner_of(peer) as int;
            &&& d1.outcomes_ok() && d1.uowner() == d0.uowner()
            &&& w ==> d0.ucands().contains_key(yp) && d0.ucands()[yp] == spec::Cand::Waiting
                    && d1.ucands() == learn_cands(d0.ucands(), yp, cl)
                    && d0.uowner().contains_key(yp) && d0.uowner()[yp] == ow && 0 <= ow < d0.npaths()
            &&& !w ==> d1.ucands() == d0.ucands()
            &&& d0.ucands().contains_key(yp) && crate::protocol::Kademlia::lookup_defs::awaiting_cand(d0.ucands()[yp]) ==> w
            &&& forall|i: int| 0 <= i < d1.npaths() ==> #[trigger] d1.path(i).cands() == (if !w { d0.path(i).cands() }
                    else if i == ow { if d0.path(ow).spec_finished() { d0.path(i).cands() } else { learn_cands(d0.path(i).cands(), yp, cl) } }
                    else { cands_outcome(d0.path(i).cands(), d0.path(i).spec_finished(), yp, spec::Cand::Succeeded) })
        }),
    {
        let w = d0.is_contacted(peer) && d0.cache_of(peer) == spec::Cand::Waiting;
        let yp = peer_rank(peer);
        let ow = d0.owner_of(peer) as int;
        assert forall|i: int| 0 <= i < d1.npaths() && d0.is_contacted(peer) && (i != ow || !r)
            implies #[trigger] d1.path(i).cands() == cands_outcome(d0.path(i).cands(), d0.path(i).spec_finished(), yp,
                spec::Cand::Succeeded) by {}
        assert forall|i: int| 0 <= i < d1.npaths() && !d0.is_contacted(peer) implies #[trigger] d1.path(i).cands()
            == d0.path(i).cands() by {}
        if r {
            assert(d1.path(ow).cands() == learn_cands(d0.path(ow).cands(), yp, cl));
            assert forall|y: spec::PeerId| #[trigger] d0.path(ow).cands().contains_key(y) implies d1.path(ow).cands().contains_key(y) by {}
        }
        Self::lemma_outcome_common(d0, d1, peer, r, spec::Cand::Succeeded);
        Self::lemma_uowner_same(d0, d1, peer);
        d0.lemma_ucands(yp);
        d0.lemma_rank_of(peer);
        if w {
            d1.lemma_rank_of(peer);
            let lc = learn_cands(d0.ucands(), yp, cl);
            assert forall|y: spec::PeerId| #[trigger] d1.ucands().contains_key(y) == lc.contains_key(y)
                && (d1.ucands().contains_key(y) ==> d1.ucands()[y] == lc[y]) by {
                d0.lemma_ucands(y);
                d1.lemma_ucands(y);
                if y != yp { Self::lemma_rank_moved(d0, d1, peer, y); }
                if exists|i: int| 0 <= i < d0.npaths() && #[trigger] d0.path(i).cands().contains_key(y) {
                    let i = choose|i: int| 0 <= i < d0.npaths() && #[trigger] d0.path(i).cands().contains_key(y);
                    assert(d1.path(i).cands().contains_key(y));
                }
                if exists|i: int| 0 <= i < d1.npaths() && #[trigger] d1.path(i).cands().contains_key(y) {
                    let i = choose|i: int| 0 <= i < d1.npaths() && #[trigger] d1.path(i).cands().contains_key(y);
                    if i != ow { assert(d0.path(i).cands().contains_key(y)); }
                    else if !d0.path(ow).cands().contains_key(y) { assert(cl.to_set().contains(y)); }
                }
            }
            assert(d1.ucands() =~= lc);
        } else {
            assert forall|i: int| 0 <= i < d0.npaths() implies (#[trigger] d1.path(i)).cands().dom() == d0.path(i).cands().dom() by {}
            Self::lemma_ucands_same(d0, d1, peer);
        }
    }

    /// [port, K7-2] `finish` in the spec's terms: the union view stays, every path finished.
    pub(crate) proof fn lemma_finish_view(d0: Self, d1: Self)
        requires
            d0.wf(), d0.outcomes_ok(), d1.wf(), d1.npaths() == d0.npaths(), d1.spec_finished(), d1.glearned() == d0.glearned(),
            forall|p: PeerId| #[trigger] d1.is_contacted(p) == d0.is_contacted(p),
            forall|p: PeerId| #[trigger] d0.is_contacted(p) ==> d1.owner_of(p) == d0.owner_of(p) && d1.cache_of(p) == d0.cache_of(p),
            forall|i: int| 0 <= i < d1.npaths() ==> (#[trigger] d1.path(i)).cands() == d0.path(i).cands(),
        ensures d1.outcomes_ok(), d1.ucands() == d0.ucands(), d1.uowner() == d0.uowner(),
    {
        assert forall|i: int| 0 <= i < d0.npaths() implies (#[trigger] d1.path(i)).cands().dom() == d0.path(i).cands().dom() by {}
        Self::lemma_ucands_same(d0, d1, arbitrary());
        assert forall|p: PeerId| #[trigger] d1.is_contacted(p) && d1.cache_of(p) == spec::Cand::Waiting implies
            d1.path(d1.owner_of(p) as int).cands().contains_key(peer_rank(p))
            && (d1.path(d1.owner_of(p) as int).spec_finished()
                || crate::protocol::Kademlia::lookup_defs::awaiting_cand(d1.path(d1.owner_of(p) as int).cands()[peer_rank(p)])) by {
            assert(d0.is_contacted(p));
            assert(d1.path(d0.owner_of(p) as int).cands() == d0.path(d0.owner_of(p) as int).cands());
        }
        assert(d1.waiting_ok());
    }

    /// [port, K7-2] What `on_failure` and `on_success` share: the outcome `o` recorded if none was ([fix, KAD-10] whoever
    /// takes it), every path that has not finished and waits for the peer taking it (the owner's learning too), the
    /// outcomes consistent.
    proof fn lemma_outcome_common(d0: Self, d1: Self, peer: PeerId, r: bool, o: spec::Cand)
        requires
            d0.wf(), d0.outcomes_ok(), d1.wf(), d1.npaths() == d0.npaths(),
            o == spec::Cand::Failed || o == spec::Cand::Succeeded,
            forall|p: PeerId| #[trigger] d1.is_contacted(p) == d0.is_contacted(p),
            forall|p: PeerId| #[trigger] d0.is_contacted(p) ==> d1.owner_of(p) == d0.owner_of(p)
                && (p != peer ==> d1.cache_of(p) == d0.cache_of(p)),
            d0.is_contacted(peer) ==> d1.cache_of(peer) == (if d0.cache_of(peer) == spec::Cand::Waiting { o } else { d0.cache_of(peer) }),
            r ==> d0.is_contacted(peer),
            d0.is_contacted(peer) ==> r == {
                let ow = d0.path(d0.owner_of(peer) as int);
                !ow.spec_finished() && ow.cands().contains_key(peer_rank(peer))
                    && (ow.cands()[peer_rank(peer)] == spec::Cand::Waiting || ow.cands()[peer_rank(peer)] == spec::Cand::Unresponsive)
            },
            forall|i: int| 0 <= i < d1.npaths() ==> (#[trigger] d1.path(i)).spec_finished() == d0.path(i).spec_finished(),
            forall|i: int| 0 <= i < d1.npaths() && d0.is_contacted(peer) && (i != d0.owner_of(peer) as int || !r)
                ==> #[trigger] d1.path(i).cands() == cands_outcome(d0.path(i).cands(), d0.path(i).spec_finished(), peer_rank(peer), o),
            forall|i: int| 0 <= i < d1.npaths() && !d0.is_contacted(peer) ==> #[trigger] d1.path(i).cands() == d0.path(i).cands(),
            // the owner's path, if it took the outcome: the peer is `o` there, every other peer it knew is as it was, a
            // new one not contacted
            r ==> d1.path(d0.owner_of(peer) as int).cands().contains_key(peer_rank(peer))
                && d1.path(d0.owner_of(peer) as int).cands()[peer_rank(peer)] == o
                && forall|y: spec::PeerId| #[trigger] d1.path(d0.owner_of(peer) as int).cands().contains_key(y) && y != peer_rank(peer)
                    ==> if d0.path(d0.owner_of(peer) as int).cands().contains_key(y) {
                        d1.path(d0.owner_of(peer) as int).cands()[y] == d0.path(d0.owner_of(peer) as int).cands()[y]
                    } else { d1.path(d0.owner_of(peer) as int).cands()[y] == spec::Cand::NotContacted },
            r ==> forall|y: spec::PeerId| #[trigger] d0.path(d0.owner_of(peer) as int).cands().contains_key(y)
                ==> d1.path(d0.owner_of(peer) as int).cands().contains_key(y),
        ensures
            d1.outcomes_ok(),
            d0.is_contacted(peer) && d0.cache_of(peer) == spec::Cand::Waiting ==> r == !d0.path(d0.owner_of(peer) as int).spec_finished(),
            d0.is_contacted(peer) && d0.cache_of(peer) != spec::Cand::Waiting ==> !r && d1.cache_of(peer) == d0.cache_of(peer)
                && forall|i: int| 0 <= i < d1.npaths() ==> #[trigger] d1.path(i).cands() == d0.path(i).cands(),
    {
        let yp = peer_rank(peer);
        let ow = d0.owner_of(peer) as int;
        if d0.is_contacted(peer) && d0.cache_of(peer) == spec::Cand::Waiting {
            assert(d0.path(ow).cands().contains_key(yp)); // `waiting_ok`
        }
        if d0.is_contacted(peer) && d0.cache_of(peer) != spec::Cand::Waiting {
            assert forall|i: int| 0 <= i < d1.npaths() implies #[trigger] d1.path(i).cands() == d0.path(i).cands() by {
                if !d0.path(i).spec_finished() && d0.path(i).cands().contains_key(yp) {
                    assert(!crate::protocol::Kademlia::lookup_defs::awaiting_cand(d0.path(i).cands()[yp]));
                }
            }
        }
        // the recorded outcomes
        assert forall|p: PeerId| #[trigger] d1.is_contacted(p) && d1.cache_of(p) != spec::Cand::Waiting implies
            forall|i: int| 0 <= i < d1.npaths() && !(#[trigger] d1.path(i)).spec_finished()
                && d1.path(i).cands().contains_key(peer_rank(p))
                ==> !crate::protocol::Kademlia::lookup_defs::awaiting_cand(d1.path(i).cands()[peer_rank(p)]) by {
            lemma_rank_inj(p, peer);
            let yq = peer_rank(p);
            assert forall|i: int| 0 <= i < d1.npaths() && !(#[trigger] d1.path(i)).spec_finished()
                && d1.path(i).cands().contains_key(yq)
                implies !crate::protocol::Kademlia::lookup_defs::awaiting_cand(d1.path(i).cands()[yq]) by {
                if p == peer {
                    if d0.cache_of(peer) != spec::Cand::Waiting {
                        assert(d1.path(i).cands() == d0.path(i).cands());
                    } else if i != ow || !r {
                        assert(d1.path(i).cands() == cands_outcome(d0.path(i).cands(), d0.path(i).spec_finished(), yp, o));
                    }
                } else {
                    assert(d0.is_contacted(p) && d0.cache_of(p) != spec::Cand::Waiting);
                    if d0.is_contacted(peer) && r && i == ow {
                        if d0.path(i).cands().contains_key(yq) {
                            assert(!crate::protocol::Kademlia::lookup_defs::awaiting_cand(d0.path(i).cands()[yq]));
                        }
                    } else if d0.is_contacted(peer) {
                        assert(d1.path(i).cands() == cands_outcome(d0.path(i).cands(), d0.path(i).spec_finished(), yp, o));
                        assert(d0.path(i).cands().contains_key(yq));
                    } else {
                        assert(d0.path(i).cands().contains_key(yq));
                    }
                }
            }
        }
        assert(d1.recorded_ok());
        // [fix, KAD-10] the peers not answered yet: another peer than `peer`, its owner's path as it was there
        assert forall|p: PeerId| #[trigger] d1.is_contacted(p) && d1.cache_of(p) == spec::Cand::Waiting implies
            d1.path(d1.owner_of(p) as int).cands().contains_key(peer_rank(p))
            && (d1.path(d1.owner_of(p) as int).spec_finished()
                || crate::protocol::Kademlia::lookup_defs::awaiting_cand(d1.path(d1.owner_of(p) as int).cands()[peer_rank(p)])) by {
            lemma_rank_inj(p, peer);
            assert(p != peer);
            assert(d0.is_contacted(p) && d0.cache_of(p) == spec::Cand::Waiting);
            let op = d0.owner_of(p) as int;
            let yq = peer_rank(p);
            assert(d0.path(op).cands().contains_key(yq));
            if d0.is_contacted(peer) && r && op == ow {
                assert(d1.path(op).cands().contains_key(yq));
            } else if d0.is_contacted(peer) {
                assert(d1.path(op).cands() == cands_outcome(d0.path(op).cands(), d0.path(op).spec_finished(), yp, o));
            } else {
                assert(d1.path(op).cands() == d0.path(op).cands());
            }
        }
        assert(d1.waiting_ok());
    }
    /// [port, K7-2, T13-shell] `with_config` after its generic conversions: the known peers collected (`take(K_VALUE)`),
    /// one closest iterator per unit of parallelism over them; `(0..p).map(|_| ..).collect()` -> the same loop.
    pub(crate) fn with_config_collected(config: ClosestPeersIterConfig, target: KeyBytes, peers: Vec<Key<PeerId>>) -> (r: Self)
        requires
            bounded_dur(config.peer_timeout),
            forall|j: int| 0 <= j < peers@.len() ==> (#[trigger] peers@[j]).spec_bytes()
                == kb_of(peer_bytes(peers@[j].spec_preimage())),
        ensures
            r.wf(), r.npaths() == config.parallelism.get(), r.npaths() >= 1, r.spec_target() == target,
            r.glearned() == Set::<spec::PeerId>::empty(), // [fix, KAD-10]
            forall|p: PeerId| !r.is_contacted(p),
            forall|i: int| 0 <= i < r.npaths() ==> !(#[trigger] r.path(i)).spec_finished() && r.path(i).spec_target() == target
                && r.path(i).spec_num_results() == config.num_results.get()
                && (forall|x: spec::PeerId| #[trigger] r.path(i).cands().contains_key(x)
                    <==> exists|j: int| 0 <= j < peers@.len() && peer_rank((#[trigger] peers@[j]).spec_preimage()) == x)
                && (forall|x: spec::PeerId| #[trigger] r.path(i).cands().contains_key(x) ==> r.path(i).cands()[x] == spec::Cand::NotContacted),
    {
        let mut iters: Vec<ClosestPeersIter> = Vec::new();
        let n = config.parallelism.get();
        let mut k: usize = 0;
        while k < n
            invariant
                k <= n, n == config.parallelism.get(), iters@.len() == k,
                bounded_dur(config.peer_timeout),
                forall|j: int| 0 <= j < peers@.len() ==> (#[trigger] peers@[j]).spec_bytes()
                    == kb_of(peer_bytes(peers@[j].spec_preimage())),
                forall|i: int| 0 <= i < k ==> (#[trigger] iters@[i]).wf() && !iters@[i].spec_finished()
                    && iters@[i].spec_target() == target && iters@[i].spec_num_results() == config.num_results.get()
                    && (forall|x: spec::PeerId| #[trigger] iters@[i].cands().contains_key(x)
                        <==> exists|j: int| 0 <= j < peers@.len() && peer_rank((#[trigger] peers@[j]).spec_preimage()) == x)
                    && (forall|x: spec::PeerId| #[trigger] iters@[i].cands().contains_key(x) ==> iters@[i].cands()[x] == spec::Cand::NotContacted),
            decreases n - k,
        {
            // [port, K7-2, T9-derive] `config.clone()` -> the derived clone written out; [T9-call] `peers.clone()` -> the forward
            // `keys_clone_k3`; `ClosestPeersIter::with_config` (a generic shell) -> its body, `with_config_collected`
            let cfg = ClosestPeersIterConfig { parallelism: config.parallelism, num_results: config.num_results,
                peer_timeout: config.peer_timeout };
            iters.push(ClosestPeersIter::with_config_collected(cfg, target, keys_clone_k3(&peers)));
            k += 1;
        }
        proof { vstd::std_specs::nonzero::axiom_nonzero_is_not_zero(config.parallelism); }
        let iters_len = iters.len();

        ClosestDisjointPeersIter {
            target,
            iters,
            iter_order: IterOrderK3::new(iters_len),
            contacted_peers: HashMap::new(),
            glearned: Ghost(Set::empty()), // [fix, KAD-10, I]
        }
    }

    /// Callback for informing the iterator about a failed request to a peer.
    ///
    /// If the iterator is currently waiting for a result from `peer`,
    /// the iterator state is updated and `true` is returned. In that
    /// case, after calling this function, `next` should eventually be
    /// called again to obtain the new state of the iterator.
    ///
    /// If the iterator is finished, it is not currently waiting for a
    /// result from `peer`, or a result for `peer` has already been reported,
    /// calling this function has no effect and `false` is returned.
    pub(crate) fn on_failure(&mut self, peer: &PeerId) -> (r: bool)
        requires old(self).wf(),
        ensures
            self.wf(), self.npaths() == old(self).npaths(), self.spec_target() == old(self).spec_target(),
            // [port, K7-2] contract: every path waiting for a contacted peer fails it; [fix, KAD-10] the outcome is
            // recorded if none was, whoever takes it
            forall|p: PeerId| #[trigger] self.is_contacted(p) == old(self).is_contacted(p),
            forall|p: PeerId| #[trigger] old(self).is_contacted(p) ==> self.owner_of(p) == old(self).owner_of(p)
                && (p != *peer ==> self.cache_of(p) == old(self).cache_of(p)),
            old(self).is_contacted(*peer) ==> self.cache_of(*peer) == (if old(self).cache_of(*peer) == spec::Cand::Waiting {
                spec::Cand::Failed } else { old(self).cache_of(*peer) }),
            self.glearned() == old(self).glearned(),
            // [port, K7-2] the spec's `failed`: the outcome of the request is recorded (the union view's state)
            old(self).is_contacted(*peer) && old(self).cache_of(*peer) == spec::Cand::Waiting
                ==> self.cache_of(*peer) == spec::Cand::Failed,
            r ==> old(self).is_contacted(*peer),
            old(self).is_contacted(*peer) ==> r == {
                let o = old(self).path(old(self).owner_of(*peer) as int);
                !o.spec_finished() && o.cands().contains_key(peer_rank(*peer))
                    && (o.cands()[peer_rank(*peer)] == spec::Cand::Waiting || o.cands()[peer_rank(*peer)] == spec::Cand::Unresponsive)
            },
            forall|i: int| 0 <= i < self.npaths() ==> (#[trigger] self.path(i)).spec_finished() == old(self).path(i).spec_finished()
                && self.path(i).spec_target() == old(self).path(i).spec_target()
                && self.path(i).spec_num_results() == old(self).path(i).spec_num_results()
                && self.path(i).cands() == (if old(self).is_contacted(*peer) { cands_outcome(old(self).path(i).cands(),
                    old(self).path(i).spec_finished(), peer_rank(*peer), spec::Cand::Failed) } else { old(self).path(i).cands() }),
    {
        let mut updated = false;

        // [port, K7-2, T3] `if let Some(PeerState { initiated_by, response }) = self.contacted_peers.get_mut(peer)` ->
        // the owner read first (`get`), the response written through `get_mut` after the owner's callback (the same
        // order of effects: the owner, then the cache, then the other paths)
        let ghost old_self = *self;
        let owner: Option<usize> = match self.contacted_peers.get(peer) { Some(ps) => Some(ps.initiated_by.0), None => None };
        if let Some(initiated_by) = owner {
            updated = self.iters[initiated_by].on_failure(peer); // [port, K7-2, T3] `self.iters[*initiated_by]`: the `IndexMut` impl

            // [fix, KAD-10] `if updated` -> record the outcome if none is recorded yet, even when the owning path has
            // finished (and so took nothing): a path that reaches the peer later must not wait for a request no longer out
            match self.contacted_peers.get_mut(peer) {
                Some(ps) => { if let ResponseState::Waiting = ps.response { ps.response = ResponseState::Failed; } }
                None => {}
            }

            // [port, K7-2, T3] `for (i, iter) in &mut self.iters.iter_mut().enumerate()` -> a loop over the indices
            let mut i: usize = 0;
            while i < self.iters.len()
                invariant
                    self.iters@.len() == old_self.iters@.len(), i <= self.iters@.len(), (initiated_by as int) < self.iters@.len(),
                    self.iter_order == old_self.iter_order, self.target == old_self.target,
                    self.contacted_peers@.dom() == old_self.contacted_peers@.dom(),
                    forall|p: PeerId| #[trigger] self.contacted_peers@.contains_key(p) ==> self.contacted_peers@[p].initiated_by
                        == old_self.contacted_peers@[p].initiated_by && (p != *peer ==> self.contacted_peers@[p] == old_self.contacted_peers@[p]),
                    self.contacted_peers@[*peer].response == (if old_self.contacted_peers@[*peer].response is Waiting {
                        ResponseState::Failed } else { old_self.contacted_peers@[*peer].response }),
                    self.glearned == old_self.glearned,
                    old_self.contacted_peers@.contains_key(*peer), old_self.contacted_peers@[*peer].initiated_by.0 == initiated_by,
                    updated == { let o = old_self.iters@[initiated_by as int];
                        !o.spec_finished() && o.cands().contains_key(peer_rank(*peer))
                            && (o.cands()[peer_rank(*peer)] == spec::Cand::Waiting || o.cands()[peer_rank(*peer)] == spec::Cand::Unresponsive) },
                    forall|j: int| 0 <= j < self.iters@.len() ==> (#[trigger] self.iters@[j]).wf()
                        && self.iters@[j].spec_finished() == old_self.iters@[j].spec_finished()
                        && self.iters@[j].spec_target() == old_self.iters@[j].spec_target()
                        && self.iters@[j].spec_num_results() == old_self.iters@[j].spec_num_results()
                        && self.iters@[j].cands() == (if j < i || j == initiated_by as int { cands_outcome(old_self.iters@[j].cands(),
                            old_self.iters@[j].spec_finished(), peer_rank(*peer), spec::Cand::Failed) } else { old_self.iters@[j].cands() }),
                decreases self.iters@.len() - i,
            {
                if i != initiated_by { // [port, K7-2, T3] `IteratorIndex(i) != *initiated_by`
                    // This iterator never triggered an actual request to the
                    // given peer - thus ignore the returned boolean.
                    self.iters[i].on_failure(peer);
                }
                i += 1;
            }
        }

        updated
    }

    /// Callback for delivering the result of a successful request to a peer.
    ///
    /// Delivering results of requests back to the iterator allows the iterator
    /// to make progress. The iterator is said to make progress either when the
    /// given `closer_peers` contain a peer closer to the target than any peer
    /// seen so far, or when the iterator did not yet accumulate `num_results`
    /// closest peers and `closer_peers` contains a new peer, regardless of its
    /// distance to the target.
    ///
    /// If the iterator is currently waiting for a result from `peer`,
    /// the iterator state is updated and `true` is returned. In that
    /// case, after calling this function, `next` should eventually be
    /// called again to obtain the new state of the iterator.
    ///
    /// If the iterator is finished, it is not currently waiting for a
    /// result from `peer`, or a result for `peer` has already been reported,
    /// calling this function has no effect and `false` is returned.
    pub(crate) fn on_success_collected(&mut self, peer: &PeerId, closer_peers: Vec<PeerId>) -> (r: bool)
        requires old(self).wf(),
        ensures
            self.wf(), self.npaths() == old(self).npaths(), self.spec_target() == old(self).spec_target(),
            // [port, K7-2] contract: the owner learns the reply, every other path waiting for the peer learns it answered;
            // [fix, KAD-10] the outcome is recorded if none was, whoever takes it, and the reply's peers are learned
            forall|p: PeerId| #[trigger] self.is_contacted(p) == old(self).is_contacted(p),
            forall|p: PeerId| #[trigger] old(self).is_contacted(p) ==> self.owner_of(p) == old(self).owner_of(p)
                && (p != *peer ==> self.cache_of(p) == old(self).cache_of(p)),
            old(self).is_contacted(*peer) ==> self.cache_of(*peer) == (if old(self).cache_of(*peer) == spec::Cand::Waiting {
                spec::Cand::Succeeded } else { old(self).cache_of(*peer) }),
            self.glearned() == (if old(self).is_contacted(*peer) && old(self).cache_of(*peer) == spec::Cand::Waiting {
                old(self).glearned().union(closer_peers@.map_values(|p: PeerId| peer_rank(p)).to_set()) } else { old(self).glearned() }),
            // [port, K7-2] the spec's `learn`: the outcome of the request is recorded (the union view's state)
            old(self).is_contacted(*peer) && old(self).cache_of(*peer) == spec::Cand::Waiting
                ==> self.cache_of(*peer) == spec::Cand::Succeeded,
            r ==> old(self).is_contacted(*peer),
            old(self).is_contacted(*peer) ==> r == {
                let o = old(self).path(old(self).owner_of(*peer) as int);
                !o.spec_finished() && o.cands().contains_key(peer_rank(*peer))
                    && (o.cands()[peer_rank(*peer)] == spec::Cand::Waiting || o.cands()[peer_rank(*peer)] == spec::Cand::Unresponsive)
            },
            forall|i: int| 0 <= i < self.npaths() ==> (#[trigger] self.path(i)).spec_finished() == old(self).path(i).spec_finished()
                && self.path(i).spec_target() == old(self).path(i).spec_target()
                && self.path(i).spec_num_results() == old(self).path(i).spec_num_results()
                && self.path(i).cands() == (if !old(self).is_contacted(*peer) { old(self).path(i).cands() }
                    else if i == old(self).owner_of(*peer) as int { if r { learn_cands(old(self).path(i).cands(), peer_rank(*peer),
                        closer_peers@.map_values(|p: PeerId| peer_rank(p))) } else { old(self).path(i).cands() } }
                    else { cands_outcome(old(self).path(i).cands(), old(self).path(i).spec_finished(), peer_rank(*peer),
                        spec::Cand::Succeeded) }),
    {
        let mut updated = false;

        // [port, K7-2, T3] as `on_failure`: the owner read first, the response written after the owner's callback
        let ghost old_self = *self;
        let ghost cl = closer_peers@.map_values(|p: PeerId| peer_rank(p)); // [fix, KAD-10, I]
        let owner: Option<usize> = match self.contacted_peers.get(peer) { Some(ps) => Some(ps.initiated_by.0), None => None };
        if let Some(initiated_by) = owner {
            // Pass the new `closer_peers` to the iterator that first yielded
            // the peer.
            updated = self.iters[initiated_by].on_success_collected(peer, closer_peers); // [port, K7-2, T3, T13-shell]

            // Mark the response as succeeded for future iterators yielding
            // this peer. There is no need to keep the `closer_peers`
            // around, given that they are only passed to the first
            // iterator.
            // [fix, KAD-10] `if updated` -> if no outcome is recorded yet, even when the owning path has finished (and
            // so took nothing): a path that reaches the peer later must not wait for a request no longer out
            match self.contacted_peers.get_mut(peer) {
                Some(ps) => { if let ResponseState::Waiting = ps.response { ps.response = ResponseState::Succeeded; } }
                None => {}
            }
            // [fix, KAD-10, I] the reply's peers, learned
            self.glearned = Ghost(if old_self.cache_of(*peer) == spec::Cand::Waiting { old_self.glearned().union(cl.to_set()) }
                else { old_self.glearned() });

            // [port, K7-2, T3] `for (i, iter) in &mut self.iters.iter_mut().enumerate()` -> a loop over the indices
            let mut i: usize = 0;
            while i < self.iters.len()
                invariant
                    self.iters@.len() == old_self.iters@.len(), i <= self.iters@.len(), (initiated_by as int) < self.iters@.len(),
                    self.iter_order == old_self.iter_order, self.target == old_self.target,
                    self.contacted_peers@.dom() == old_self.contacted_peers@.dom(),
                    forall|p: PeerId| #[trigger] self.contacted_peers@.contains_key(p) ==> self.contacted_peers@[p].initiated_by
                        == old_self.contacted_peers@[p].initiated_by && (p != *peer ==> self.contacted_peers@[p] == old_self.contacted_peers@[p]),
                    self.contacted_peers@[*peer].response == (if old_self.contacted_peers@[*peer].response is Waiting {
                        ResponseState::Succeeded } else { old_self.contacted_peers@[*peer].response }),
                    self.glearned@ == (if old_self.cache_of(*peer) == spec::Cand::Waiting { old_self.glearned().union(cl.to_set()) }
                        else { old_self.glearned() }),
                    old_self.contacted_peers@.contains_key(*peer), old_self.contacted_peers@[*peer].initiated_by.0 == initiated_by,
                    updated == { let o = old_self.iters@[initiated_by as int];
                        !o.spec_finished() && o.cands().contains_key(peer_rank(*peer))
                            && (o.cands()[peer_rank(*peer)] == spec::Cand::Waiting || o.cands()[peer_rank(*peer)] == spec::Cand::Unresponsive) },
                    forall|j: int| 0 <= j < self.iters@.len() ==> (#[trigger] self.iters@[j]).wf()
                        && self.iters@[j].spec_finished() == old_self.iters@[j].spec_finished()
                        && self.iters@[j].spec_target() == old_self.iters@[j].spec_target()
                        && self.iters@[j].spec_num_results() == old_self.iters@[j].spec_num_results()
                        && self.iters@[j].cands() == (if j == initiated_by as int { if updated { learn_cands(old_self.iters@[j].cands(),
                                peer_rank(*peer), closer_peers@.map_values(|p: PeerId| peer_rank(p))) } else { old_self.iters@[j].cands() } }
                            else if j < i { cands_outcome(old_self.iters@[j].cands(), old_self.iters@[j].spec_finished(),
                                peer_rank(*peer), spec::Cand::Succeeded) } else { old_self.iters@[j].cands() }),
                decreases self.iters@.len() - i,
            {
                if i != initiated_by { // [port, K7-2, T3] `IteratorIndex(i) != *initiated_by`
                    // Only report the success to all remaining not-first
                    // iterators. Do not pass the `closer_peers` in order to
                    // uphold the S/Kademlia disjoint paths guarantee.
                    //
                    // This iterator never triggered an actual request to the
                    // given peer - thus ignore the returned boolean.
                    let ghost before = self.iters@[i as int];
                    self.iters[i].on_success_collected(peer, Vec::new()); // [port, K7-2, T13-shell] `std::iter::empty()`
                    proof {
                        let e = Seq::<PeerId>::empty().map_values(|p: PeerId| peer_rank(p));
                        assert(e =~= Seq::<spec::PeerId>::empty());
                        if before.cands().contains_key(peer_rank(*peer)) {
                            assert(learn_cands(before.cands(), peer_rank(*peer), e) =~= before.cands().insert(peer_rank(*peer), spec::Cand::Succeeded));
                        }
                    }
                }
                i += 1;
            }
        }

        updated
    }

    #[verifier::exec_allows_no_decreases_clause] // [port, K7-2] the inner loop ends when the path yields no contacted
                                                  // peer (each yield turns a candidate not contacted into another state)
    #[verifier::spinoff_prover] // [port, K7-2] a separate solver
    pub(crate) fn next(&mut self, now: Instant) -> (r: PeersIterState<'_>)
        requires old(self).wf(), old(self).outcomes_ok(), old(self).agree(), crate::ports::kad::shims::web_time::clock_reading(now),
        ensures
            self.wf(), self.glearned() == old(self).glearned(), self.npaths() == old(self).npaths(), self.spec_target() == old(self).spec_target(),
            self.agree(), self.path(0).spec_num_results() == old(self).path(0).spec_num_results(),
            // [port, K7-2] in the spec's terms (`lemma_next_view`): the union view gains the contacted peer, each path
            // moved over the union view before, the outcomes stay consistent
            self.outcomes_ok(),
            contact_of(r) is None ==> self.ucands() == old(self).ucands() && self.uowner() == old(self).uowner(),
            contact_of(r) matches Some(q) ==> old(self).ucands().contains_key(peer_rank(q))
                && old(self).ucands()[peer_rank(q)] == spec::Cand::NotContacted
                && self.ucands() == old(self).ucands().insert(peer_rank(q), spec::Cand::Waiting)
                && !old(self).uowner().contains_key(peer_rank(q))
                && self.uowner() == old(self).uowner().insert(peer_rank(q), self.owner_of(q)),
            forall|i: int| 0 <= i < self.npaths() ==> moved(old(self).path(i).cands(), old(self).path(i).spec_finished(),
                (#[trigger] self.path(i)).cands(), self.path(i).spec_finished(), old(self).ucands(), self.ux(contact_of(r), i)),
            forall|i: int| 0 <= i < self.npaths() ==> (#[trigger] self.path(i)).spec_target() == old(self).path(i).spec_target()
                && self.path(i).spec_num_results() == old(self).path(i).spec_num_results()
                && (self.path(i).spec_finished() && !old(self).path(i).spec_finished() ==> crate::protocol::Kademlia::lookup_defs::ready(
                    self.path(i).cands(), self.path(i).spec_num_results(), crate::ports::kad::surface::views::key_of_kb(self.path(i).spec_target()))),
            // [port, K7-2] contract: each path steps (times out, joins contacted peers, or contacts the peer returned,
            // which no path contacted before and whose request is now waited for)
            forall|p: PeerId| #[trigger] self.is_contacted(p) == (old(self).is_contacted(p) || contact_of(r) == Some(p)),
            forall|p: PeerId| #[trigger] old(self).is_contacted(p) ==> self.owner_of(p) == old(self).owner_of(p)
                && self.cache_of(p) == old(self).cache_of(p),
            r matches PeersIterState::Waiting(Some(c)) ==> (c matches std::borrow::Cow::Owned(q) && !old(self).is_contacted(q)
                && !old(self).rank_contacted(peer_rank(q)) && self.cache_of(q) == spec::Cand::Waiting
                && (self.owner_of(q) as int) < self.npaths()
                && old(self).path(self.owner_of(q) as int).cands().contains_key(peer_rank(q))
                && old(self).path(self.owner_of(q) as int).cands()[peer_rank(q)] == spec::Cand::NotContacted
                && self.path(self.owner_of(q) as int).cands()[peer_rank(q)] == spec::Cand::Waiting
                && !self.path(self.owner_of(q) as int).spec_finished()),
            forall|i: int| 0 <= i < self.npaths() ==> #[trigger] path_stepped(old(self).path(i), self.path(i), *old(self),
                self.contact_x(r, i)),
            (r is Finished) == self.spec_finished(),
            old(self).spec_finished() ==> r is Finished,
    {
        let mut state = None;
        let ghost old_self = *self;
        let ghost n = self.iters@.len() as nat;
        let ghost p0 = self.iter_order.pos();
        let ghost mut unf: int = 0; // [port, K7-2] a path that did not finish, once `state` is set

        // Ensure querying each iterator at most once.
        // [port, K7-2, T3] `for _ in 0..self.iters.len()` -> the same loop over a counter
        let len = self.iters.len();
        let mut k: usize = 0;
        proof { assert((p0 + 0nat) % n == p0) by (nonlinear_arith) requires p0 < n; }
        while k < len
            invariant
                len == old_self.iters@.len(), n == len, k <= len, n > 0, p0 < n, old_self == *old(self), old_self.wf(),
                old_self.outcomes_ok(), old_self.agree(),
                self.iter_order.pos() < n,
                self.iters@.len() == old_self.iters@.len(), self.target == old_self.target,
                self.contacted_peers == old_self.contacted_peers, self.glearned == old_self.glearned,
                self.iter_order.n() == n, self.iter_order.pos() == (p0 + (k as nat)) % n,
                crate::ports::kad::shims::web_time::clock_reading(now),
                forall|j: int| 0 <= j < self.iters@.len() ==> #[trigger] path_stepped(old_self.iters@[j], self.iters@[j], old_self, None),
                state matches Some(st) ==> (st matches PeersIterState::Waiting(None) || st is WaitingAtCapacity),
                state is None ==> forall|j: nat| j < k ==> self.iters@[#[trigger] cyc(p0, n, j) as int].spec_finished(),
                state is Some ==> 0 <= unf < n && !self.iters@[unf].spec_finished()
                    && exists|ju: nat| ju < k && #[trigger] cyc(p0, n, ju) == unf,
                old_self.spec_finished() ==> state is None,
            decreases len - k,
        {
            let i = self.iter_order.next_k3().0; // [port, K7-2, T9-call, T3] `.next().expect(..)`, the index's value
            let ghost ki = k as nat;
            proof {
                assert(i == (p0 + ki) % n);
                assert(((p0 + ki) % n + 1) % n == (p0 + ki + 1) % n) by {
                    let a = (p0 + ki) as int;
                    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a, n as int);
                    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(a / (n as int), a % (n as int) + 1, n as int);
                }
                assert((p0 + ki + 1) % n < n) by (nonlinear_arith) requires n > 0;
                assert((p0 + ki) % n < n) by (nonlinear_arith) requires n > 0;
                // an unfinished path seen before is another path
                if state is Some {
                    let ju = choose|ju: nat| ju < k && #[trigger] cyc(p0, n, ju) == unf;
                    lemma_cycle_distinct(p0, n, ju, ki);
                }
            }
            // [port, K7-2, T3] `let iter = &mut self.iters[i]` -> `self.iters[i]` at each use (the same element)

            loop
                invariant_except_break
                    state is None ==> forall|j: nat| j < k ==> self.iters@[#[trigger] cyc(p0, n, j) as int].spec_finished(),
                    state is Some ==> 0 <= unf < n && unf != i && !self.iters@[unf].spec_finished()
                        && exists|ju: nat| ju < k && #[trigger] cyc(p0, n, ju) == unf,
                invariant
                    (i as int) < self.iters@.len(), self.iters@.len() == old_self.iters@.len(), self.target == old_self.target,
                    self.contacted_peers == old_self.contacted_peers, self.glearned == old_self.glearned, self.iter_order.n() == n, self.iter_order.pos() == (p0 + ki + 1) % n,
                    i == (p0 + ki) % n, ki == k, k < len, len == n, n > 0, p0 < n, old_self == *old(self),
                    n == self.iters@.len(), old_self.wf(), old_self.outcomes_ok(), old_self.agree(),
                    self.iter_order.pos() < n, (i as int) < n,
                    crate::ports::kad::shims::web_time::clock_reading(now),
                    forall|j: int| 0 <= j < self.iters@.len() ==> #[trigger] path_stepped(old_self.iters@[j], self.iters@[j], old_self, None),
                    state matches Some(st) ==> (st matches PeersIterState::Waiting(None) || st is WaitingAtCapacity),
                    old_self.spec_finished() ==> state is None,
                ensures
                    state is None ==> forall|j: nat| j < k + 1 ==> self.iters@[#[trigger] cyc(p0, n, j) as int].spec_finished(),
                    state is Some ==> 0 <= unf < n && !self.iters@[unf].spec_finished()
                        && exists|ju: nat| ju < k + 1 && #[trigger] cyc(p0, n, ju) == unf,
            {
                let ghost before = self.iters@[i as int];
                let ghost others = self.iters@;
                proof {
                    assert(path_stepped(old_self.iters@[i as int], self.iters@[i as int], old_self, None));
                    if old_self.spec_finished() { assert(old_self.path(i as int).spec_finished()); }
                }
                let st = self.iters[i].next(now);
                match st {
                    PeersIterState::Waiting(None) => {
                        proof { lemma_step_compose(old_self, old_self.iters@[i as int], before, self.iters@[i as int]); }
                        match state {
                            Some(PeersIterState::Waiting(Some(_))) => {
                                // [`ClosestDisjointPeersIter::next`] returns immediately once a
                                // [`ClosestPeersIter`] yielded a peer. Thus this state is
                                // unreachable.
                                crate::ports::kad::shims::std_specs::abort("internal error: entered unreachable code"); // [port, K7-2] `unreachable!()`
                            }
                            Some(PeersIterState::Waiting(None)) => {}
                            Some(PeersIterState::WaitingAtCapacity) => {
                                // At least one ClosestPeersIter is no longer at capacity, thus the
                                // composite ClosestDisjointPeersIter is no longer at capacity.
                                state = Some(PeersIterState::Waiting(None))
                            }
                            Some(PeersIterState::Finished) => {
                                // `state` is never set to `Finished`.
                                crate::ports::kad::shims::std_specs::abort("internal error: entered unreachable code"); // [port, K7-2] `unreachable!()`
                            }
                            None => state = Some(PeersIterState::Waiting(None)),
                        };
                        proof {
                            // the path just visited did not finish (it waits)
                            unf = i as int;
                            assert(cyc(p0, n, ki) == unf);
                        }

                        break;
                    }
                    PeersIterState::Waiting(Some(peer)) => {
                        // [port, K7-2, T3, T9-call] `self.contacted_peers.get_mut(&*peer)` and `peer.into_owned()` -> the
                        // peer owned first (the forward `cow_peer_owned`), then the lookup (the same peer, the same entry)
                        let peer = crate::ports::kad::shims::std_specs::cow_peer_owned(peer);
                        proof {
                            assert(self.iters@.len() == old_self.iters@.len());
                            assert(self.iter_order.n() == n);
                        }
                        let cached: Option<u8> = match self.contacted_peers.get(&peer) {
                            Some(ps) => Some(match ps.response { ResponseState::Waiting => 0u8, ResponseState::Succeeded => 1u8,
                                ResponseState::Failed => 2u8 }),
                            None => None,
                        };
                        match cached {
                            Some(response) => {
                                // Another iterator already contacted this peer.
                                let ghost mid = self.iters@[i as int];
                                proof { old_self.lemma_rank_of(peer); }
                                // [port, K7-2, T3] `match response` over the cached state, read above (`get`)
                                if response == 0u8 {
                                    // The iterator will be notified later whether the given node
                                    // was successfully contacted or not. See
                                    // [`ClosestDisjointPeersIter::on_success`] for details.
                                } else if response == 1u8 {
                                    // Given that iterator was not the first to contact the peer
                                    // it will not be made aware of the closer peers discovered
                                    // to uphold the S/Kademlia disjoint paths guarantee. See
                                    // [`ClosestDisjointPeersIter::on_success`] for details.
                                    self.iters[i].on_success_collected(&peer, Vec::new()); // [port, K7-2, T13-shell] `std::iter::empty()`
                                } else {
                                    self.iters[i].on_failure(&peer);
                                }
                                proof {
                                    let y = peer_rank(peer);
                                    let after = self.iters@[i as int];
                                    assert(old_self.cache_of(peer) == (if response == 0u8 { spec::Cand::Waiting }
                                        else if response == 1u8 { spec::Cand::Succeeded } else { spec::Cand::Failed }));
                                    if response == 1u8 {
                                        let e = Seq::<PeerId>::empty().map_values(|p: PeerId| peer_rank(p));
                                        assert(e =~= Seq::<spec::PeerId>::empty());
                                        assert(learn_cands(mid.cands(), y, e) =~= mid.cands().insert(y, spec::Cand::Succeeded));
                                    }
                                    if response == 0u8 { assert(after.cands() =~= mid.cands().insert(y, spec::Cand::Waiting)); }
                                    lemma_join_compose(old_self, old_self.iters@[i as int], before, mid, after, y);
                                    assert forall|j: int| 0 <= j < self.iters@.len() && j != i implies #[trigger] self.iters@[j] == others[j] by {}
                                }
                            }
                            None => {
                                // The iterator is the first to contact this peer.
                                proof { old_self.lemma_rank_of(peer); }
                                let ghost iters_before = self.iters@;
                                let ghost order_before = self.iter_order;
                                let ghost cp_before = self.contacted_peers@;
                                let ps = PeerState::new(IteratorIndex(i));
                                self.contacted_peers
                                    .insert(peer, ps); // [port, K7-2, T3] `peer.clone().into_owned()`: the owned peer (`Copy`)
                                proof {
                                    assert(self.iters@ == iters_before);
                                    assert(self.iter_order == order_before);
                                    assert(self.contacted_peers@ == cp_before.insert(peer, ps));
                                }
                                proof {
                                    lemma_contact_compose(old_self, old_self.iters@[i as int], before, self.iters@[i as int], peer_rank(peer));
                                    assert(old_self.iters@[i as int].cands().contains_key(peer_rank(peer)));
                                    assert(step_cand(old_self.iters@[i as int].cands()[peer_rank(peer)], before.cands()[peer_rank(peer)],
                                        old_self.rank_contacted(peer_rank(peer)), old_self.rank_cache(peer_rank(peer)), false));
                                    assert(old_self.iters@[i as int].cands()[peer_rank(peer)] == spec::Cand::NotContacted);
                                    assert forall|j: int| 0 <= j < self.iters@.len() && j != i implies #[trigger] self.iters@[j] == others[j] by {}
                                    assert forall|j: int| 0 <= j < self.iters@.len() implies (#[trigger] self.iters@[j]).wf() by {
                                        if j != i { assert(path_stepped(old_self.iters@[j], self.iters@[j], old_self, None)); }
                                    }
                                    assert(!self.path(i as int).spec_finished());
                                    assert(self.iters@.len() >= 1 && self.iter_order.n() == self.iters@.len());
                                    assert(self.iter_order.pos() < self.iters@.len());
                                    assert forall|p: PeerId| #[trigger] self.contacted_peers@.contains_key(p)
                                        implies (self.contacted_peers@[p].initiated_by.0 as int) < self.iters@.len() by {
                                        if p != peer { assert(old_self.contacted_peers@.contains_key(p)); }
                                    }
                                    // [port, K7-2] the step in the spec's terms
                                    assert forall|j: int| 0 <= j < self.npaths() implies #[trigger] path_stepped(old_self.path(j),
                                        self.path(j), old_self, self.cx(Some(peer), j)) by {
                                        if j != i { assert(path_stepped(old_self.iters@[j], self.iters@[j], old_self, None)); }
                                    }
                                    assert forall|p: PeerId| #[trigger] self.is_contacted(p) == (old_self.is_contacted(p) || Some(peer) == Some(p)) by {}
                                    assert forall|p: PeerId| #[trigger] old_self.is_contacted(p) implies self.owner_of(p) == old_self.owner_of(p)
                                        && self.cache_of(p) == old_self.cache_of(p) by { assert(p != peer); }
                                    Self::lemma_next_view(old_self, *self, Some(peer));
                                }
                                return PeersIterState::Waiting(Some(Cow::Owned(
                                    peer, // [port, K7-2, T3] `peer.into_owned()`: the owned peer
                                )));
                            }
                        }
                    }
                    PeersIterState::WaitingAtCapacity => {
                        proof { lemma_step_compose(old_self, old_self.iters@[i as int], before, self.iters@[i as int]); }
                        match state {
                            Some(PeersIterState::Waiting(Some(_))) => {
                                // [`ClosestDisjointPeersIter::next`] returns immediately once a
                                // [`ClosestPeersIter`] yielded a peer. Thus this state is
                                // unreachable.
                                crate::ports::kad::shims::std_specs::abort("internal error: entered unreachable code"); // [port, K7-2] `unreachable!()`
                            }
                            Some(PeersIterState::Waiting(None)) => {}
                            Some(PeersIterState::WaitingAtCapacity) => {}
                            Some(PeersIterState::Finished) => {
                                // `state` is never set to `Finished`.
                                crate::ports::kad::shims::std_specs::abort("internal error: entered unreachable code"); // [port, K7-2] `unreachable!()`
                            }
                            None => state = Some(PeersIterState::WaitingAtCapacity),
                        };
                        proof {
                            // the path just visited did not finish (it waits)
                            unf = i as int;
                            assert(cyc(p0, n, ki) == unf);
                        }

                        break;
                    }
                    PeersIterState::Finished => {
                        proof {
                            lemma_step_compose(old_self, old_self.iters@[i as int], before, self.iters@[i as int]);
                            assert(cyc(p0, n, ki) == i);
                            if state is Some { assert(self.iters@[unf] == others[unf]); }
                        }
                        break
                    }
                }
            }
            k += 1;
        }

        // [port, K7-2, T3] `state.unwrap_or(PeersIterState::Finished)` -> a `match`
        proof {
            assert forall|j: int| 0 <= j < self.iters@.len() implies (#[trigger] self.iters@[j]).wf() by {
                assert(path_stepped(old_self.iters@[j], self.iters@[j], old_self, None));
            }
            if state is None {
                assert forall|j: int| 0 <= j < self.npaths() implies #[trigger] self.path(j).spec_finished() by {
                    let jj = lemma_cycle_cover(p0, n, j as nat);
                    assert(self.iters@[cyc(p0, n, jj) as int].spec_finished());
                }
            } else {
                assert(!self.path(unf).spec_finished());
            }
            Self::lemma_next_view(old_self, *self, None); // [port, K7-2] the step in the spec's terms
        }
        match state { Some(st) => st, None => PeersIterState::Finished }
    }

    /// Immediately transitions the iterator to [`PeersIterState::Finished`].
    pub(crate) fn finish(&mut self)
        requires old(self).wf(),
        ensures
            self.wf(), self.glearned() == old(self).glearned(), self.npaths() == old(self).npaths(), self.spec_target() == old(self).spec_target(), self.spec_finished(),
            forall|p: PeerId| #[trigger] self.is_contacted(p) == old(self).is_contacted(p),
            forall|p: PeerId| #[trigger] old(self).is_contacted(p) ==> self.owner_of(p) == old(self).owner_of(p)
                && self.cache_of(p) == old(self).cache_of(p),
            forall|i: int| 0 <= i < self.npaths() ==> (#[trigger] self.path(i)).cands() == old(self).path(i).cands()
                && self.path(i).spec_target() == old(self).path(i).spec_target()
                && self.path(i).spec_num_results() == old(self).path(i).spec_num_results(),
    {
        // [port, K7-2, T3] `for iter in &mut self.iters` -> a loop over the indices
        let ghost old_self = *self;
        let mut i: usize = 0;
        while i < self.iters.len()
            invariant
                self.iters@.len() == old_self.iters@.len(), i <= self.iters@.len(),
                self.iter_order == old_self.iter_order, self.target == old_self.target,
                self.contacted_peers == old_self.contacted_peers, self.glearned == old_self.glearned,
                forall|j: int| 0 <= j < self.iters@.len() ==> (#[trigger] self.iters@[j]).wf()
                    && self.iters@[j].cands() == old_self.iters@[j].cands()
                    && self.iters@[j].spec_target() == old_self.iters@[j].spec_target()
                    && self.iters@[j].spec_num_results() == old_self.iters@[j].spec_num_results()
                    && (j < i ==> self.iters@[j].spec_finished()),
            decreases self.iters@.len() - i,
        {
            self.iters[i].finish();
            i += 1;
        }
    }

    /// Checks whether the iterator has finished.
    pub(crate) fn is_finished(&self) -> (r: bool)
        requires self.wf(),
        ensures r == self.spec_finished(),
    {
        // [port, K7-2, T3] `self.iters.iter().all(|i| i.is_finished())` -> the same loop, stopping at the first unfinished
        let mut i: usize = 0;
        while i < self.iters.len()
            invariant i <= self.iters@.len(), forall|j: int| 0 <= j < i ==> (#[trigger] self.iters@[j]).spec_finished(),
            decreases self.iters@.len() - i,
        {
            if !self.iters[i].is_finished() {
                proof { assert(!self.path(i as int).spec_finished()); }
                return false;
            }
            i += 1;
        }
        true
    }

    /// [port, K7-2, T13-shell] `finish_paths` over the collected peers: the path that contacted any of them finishes.
    pub(crate) fn finish_paths_collected(&mut self, peers: Vec<PeerId>) -> (r: bool)
        requires old(self).wf(),
        ensures
            self.wf(), self.glearned() == old(self).glearned(), self.npaths() == old(self).npaths(), self.spec_target() == old(self).spec_target(),
            r == self.spec_finished(),
            forall|p: PeerId| #[trigger] self.is_contacted(p) == old(self).is_contacted(p),
            forall|p: PeerId| #[trigger] old(self).is_contacted(p) ==> self.owner_of(p) == old(self).owner_of(p)
                && self.cache_of(p) == old(self).cache_of(p),
            forall|i: int| 0 <= i < self.npaths() ==> (#[trigger] self.path(i)).cands() == old(self).path(i).cands()
                && self.path(i).spec_target() == old(self).path(i).spec_target()
                && self.path(i).spec_num_results() == old(self).path(i).spec_num_results()
                && (old(self).path(i).spec_finished() ==> self.path(i).spec_finished()),
    {
        let ghost old_self = *self;
        let mut k: usize = 0;
        while k < peers.len()
            invariant
                self.iters@.len() == old_self.iters@.len(), k <= peers@.len(),
                self.iter_order == old_self.iter_order, self.target == old_self.target,
                self.contacted_peers == old_self.contacted_peers, self.glearned == old_self.glearned,
                forall|p: PeerId| #[trigger] self.contacted_peers@.contains_key(p)
                    ==> (self.contacted_peers@[p].initiated_by.0 as int) < self.iters@.len(),
                forall|j: int| 0 <= j < self.iters@.len() ==> (#[trigger] self.iters@[j]).wf()
                    && self.iters@[j].cands() == old_self.iters@[j].cands()
                    && self.iters@[j].spec_target() == old_self.iters@[j].spec_target()
                    && self.iters@[j].spec_num_results() == old_self.iters@[j].spec_num_results()
                    && (old_self.iters@[j].spec_finished() ==> self.iters@[j].spec_finished()),
            decreases peers@.len() - k,
        {
            // [port, K7-2, T3] `if let Some(PeerState { initiated_by, .. }) = self.contacted_peers.get_mut(peer)` -> `get`
            // (only read)
            let owner: Option<usize> = match self.contacted_peers.get(&peers[k]) { Some(ps) => Some(ps.initiated_by.0), None => None };
            if let Some(initiated_by) = owner {
                self.iters[initiated_by].finish();
            }
            k += 1;
        }

        self.is_finished()
    }
}
} // verus! [port, K7-2]

impl ClosestDisjointPeersIter {
    /// Creates a new iterator with a default configuration.
    #[cfg(test)]
    pub(crate) fn new<I>(target: KeyBytes, known_closest_peers: I) -> Self
    where
        I: IntoIterator<Item = Key<PeerId>>,
    {
        Self::with_config(
            ClosestPeersIterConfig::default(),
            target,
            known_closest_peers,
        )
    }

    /// Creates a new iterator with the given configuration.
    pub(crate) fn with_config<I, T>(
        config: ClosestPeersIterConfig,
        target: T,
        known_closest_peers: I,
    ) -> Self
    where
        I: IntoIterator<Item = Key<PeerId>>,
        T: Into<KeyBytes> + Clone,
    {
        // [port, K7-2, T13-shell] the peers collected as upstream collects them; the rest is `with_config_collected`
        // (in `verus!`): one closest iterator per unit of parallelism over them. NOTE (upstream): All
        // [`ClosestPeersIter`] share the same set of peers at initialization. The
        // [`ClosestDisjointPeersIter.contacted_peers`] mapping ensures that a successful response from a peer is only
        // ever passed to a single [`ClosestPeersIter`]. See [`ClosestDisjointPeersIter::on_success`] for details.
        let peers = known_closest_peers
            .into_iter()
            .take(K_VALUE.get())
            .collect::<Vec<_>>();
        Self::with_config_collected(config, target.into(), peers)
    }

    /// Callback for delivering the result of a successful request to a peer (upstream's documentation is on
    /// `on_success_collected`).
    // [port, K7-2, T13-shell] the closer peers collected; the body is `on_success_collected`, in `verus!`
    pub(crate) fn on_success<I>(&mut self, peer: &PeerId, closer_peers: I) -> bool
    where
        I: IntoIterator<Item = PeerId>,
    {
        self.on_success_collected(peer, closer_peers.into_iter().collect())
    }

    /// Finishes all paths containing one of the given peers.
    ///
    /// See [`crate::ports::kad::query::Query::try_finish`] for details.
    // [port, K7-2, T13-shell] the peers collected; the body is `finish_paths_collected`, in `verus!`
    pub(crate) fn finish_paths<'a, I>(&mut self, peers: I) -> bool
    where
        I: IntoIterator<Item = &'a PeerId>,
    {
        self.finish_paths_collected(peers.into_iter().copied().collect())
    }

    /// Note: In the case of no adversarial peers or connectivity issues along
    ///       any path, all paths return the same result, deduplicated through
    ///       the `ResultIter`, thus overall `into_result` returns
    ///       `num_results`. In the case of adversarial peers or connectivity
    ///       issues `ClosestDisjointPeersIter` tries to return the
    ///       `num_results` closest benign peers, but as it can not
    ///       differentiate benign from faulty paths it as well returns faulty
    ///       peers and thus overall returns more than `num_results` peers.
    pub(crate) fn into_result(self) -> impl Iterator<Item = PeerId> {
        let result_per_path = self
            .iters
            .into_iter()
            .map(|iter| iter.into_result().map(Key::from));

        ResultIter::new(self.target, result_per_path).map(Key::into_preimage)
    }
}


verus! { // [port, K7-2] the iterator's small types, visible to the verifier
/// Index into the [`ClosestDisjointPeersIter`] `iters` vector.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct IteratorIndex(pub(crate) usize); // [port, K7-2, T9-vis] `pub(crate)`: the contracts name it
} // verus! [port, K7-2]

impl Index<IteratorIndex> for Vec<ClosestPeersIter> {
    type Output = ClosestPeersIter;

    fn index(&self, index: IteratorIndex) -> &Self::Output {
        &self[index.0]
    }
}

impl IndexMut<IteratorIndex> for Vec<ClosestPeersIter> {
    fn index_mut(&mut self, index: IteratorIndex) -> &mut Self::Output {
        &mut self[index.0]
    }
}

verus! { // [port, K7-2]
/// State tracking the iterator that yielded (i.e. tried to contact) a peer. See
/// [`ClosestDisjointPeersIter::on_success`] for details.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct PeerState { // [port, K7-2, T9-vis] `pub(crate)`, and its fields: the contracts name them
    /// First iterator to yield the peer. Will be notified both of the outcome
    /// (success/failure) as well as the closer peers.
    pub(crate) initiated_by: IteratorIndex,
    /// Keeping track of the response state. In case other iterators later on
    /// yield the same peer, they can be notified of the response outcome.
    pub(crate) response: ResponseState,
}

impl PeerState {
    fn new(initiated_by: IteratorIndex) -> (r: Self)
        ensures r.initiated_by == initiated_by, r.response == ResponseState::Waiting, // [port, K7-2] contract
    {
        PeerState {
            initiated_by,
            response: ResponseState::Waiting,
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum ResponseState { // [port, K7-2, T9-vis] `pub(crate)`
    Waiting,
    Succeeded,
    Failed,
}
} // verus! [port, K7-2]

/// Iterator combining the result of multiple [`ClosestPeersIter`] into a single
/// deduplicated ordered iterator.
// Note: This operates under the assumption that `I` is ordered.
#[derive(Clone, Debug)]
struct ResultIter<I>
where
    I: Iterator<Item = Key<PeerId>>,
{
    target: KeyBytes,
    iters: Vec<Peekable<I>>,
}

impl<I: Iterator<Item = Key<PeerId>>> ResultIter<I> {
    fn new(target: KeyBytes, iters: impl Iterator<Item = I>) -> Self {
        ResultIter {
            target,
            iters: iters.map(Iterator::peekable).collect(),
        }
    }
}

impl<I: Iterator<Item = Key<PeerId>>> Iterator for ResultIter<I> {
    type Item = I::Item;

    fn next(&mut self) -> Option<Self::Item> {
        let target = &self.target;

        self.iters
            .iter_mut()
            // Find the iterator with the next closest peer.
            .fold(Option::<&mut Peekable<_>>::None, |iter_a, iter_b| {
                let Some(iter_a) = iter_a else {
                    return Some(iter_b);
                };

                match (iter_a.peek(), iter_b.peek()) {
                    (Some(next_a), Some(next_b)) => {
                        if next_a == next_b {
                            // Remove from one for deduplication.
                            iter_b.next();
                            return Some(iter_a);
                        }

                        if target.distance(next_a) < target.distance(next_b) {
                            Some(iter_a)
                        } else {
                            Some(iter_b)
                        }
                    }
                    (Some(_), None) => Some(iter_a),
                    (None, Some(_)) => Some(iter_b),
                    (None, None) => None,
                }
            })
            // Pop off the next closest peer from that iterator.
            .and_then(Iterator::next)
    }
}

#[cfg(test)]
mod tests {
    use std::{collections::HashSet, iter};

    use crate::ports::kad::shims::libp2p_core::multihash::Multihash;
    use quickcheck::*;

    use super::*;
    use crate::ports::kad::SHA_256_MH;

    impl Arbitrary for ResultIter<std::vec::IntoIter<Key<PeerId>>> {
        fn arbitrary(g: &mut Gen) -> Self {
            let target = Target::arbitrary(g).0;
            let num_closest_iters = g.gen_range(0..20 + 1);
            let peers = random_peers(g.gen_range(0..20 * num_closest_iters + 1), g);

            let iters = (0..num_closest_iters).map(|_| {
                let num_peers = g.gen_range(0..20 + 1);
                let mut peers = g
                    .choose_multiple(&peers, num_peers)
                    .cloned()
                    .map(Key::from)
                    .collect::<Vec<_>>();

                peers.sort_unstable_by_key(|a| target.distance(a));

                peers.into_iter()
            });

            ResultIter::new(target, iters)
        }

        fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
            let peers = self
                .iters
                .clone()
                .into_iter()
                .flatten()
                .collect::<HashSet<_>>()
                .into_iter()
                .collect::<Vec<_>>();

            let iters = self
                .iters
                .clone()
                .into_iter()
                .map(|iter| iter.collect::<Vec<_>>())
                .collect();

            Box::new(ResultIterShrinker {
                target: self.target,
                peers,
                iters,
            })
        }
    }

    struct ResultIterShrinker {
        target: KeyBytes,
        peers: Vec<Key<PeerId>>,
        iters: Vec<Vec<Key<PeerId>>>,
    }

    impl Iterator for ResultIterShrinker {
        type Item = ResultIter<std::vec::IntoIter<Key<PeerId>>>;

        /// Return an iterator of [`ResultIter`]s with each of them missing a
        /// different peer from the original set.
        fn next(&mut self) -> Option<Self::Item> {
            // The peer that should not be included.
            let peer = self.peers.pop()?;

            let iters = self.iters.clone().into_iter().filter_map(|mut iter| {
                iter.retain(|p| p != &peer);
                if iter.is_empty() {
                    return None;
                }
                Some(iter.into_iter())
            });

            Some(ResultIter::new(self.target, iters))
        }
    }

    #[derive(Clone, Debug)]
    struct ArbitraryPeerId(PeerId);

    impl Arbitrary for ArbitraryPeerId {
        fn arbitrary(g: &mut Gen) -> ArbitraryPeerId {
            let hash: [u8; 32] = core::array::from_fn(|_| u8::arbitrary(g));
            let peer_id =
                PeerId::from_multihash(Multihash::wrap(SHA_256_MH, &hash).unwrap()).unwrap();
            ArbitraryPeerId(peer_id)
        }
    }

    #[derive(Clone, Debug)]
    struct Target(KeyBytes);

    impl Arbitrary for Target {
        fn arbitrary(g: &mut Gen) -> Self {
            let peer_id = ArbitraryPeerId::arbitrary(g).0;
            Target(Key::from(peer_id).into())
        }
    }

    fn random_peers(n: usize, g: &mut Gen) -> Vec<PeerId> {
        (0..n).map(|_| ArbitraryPeerId::arbitrary(g).0).collect()
    }

    #[test]
    fn result_iter_returns_deduplicated_ordered_peer_id_stream() {
        fn prop(result_iter: ResultIter<std::vec::IntoIter<Key<PeerId>>>) {
            let expected = {
                let mut deduplicated = result_iter
                    .clone()
                    .iters
                    .into_iter()
                    .flatten()
                    .collect::<HashSet<_>>()
                    .into_iter()
                    .collect::<Vec<_>>();

                deduplicated.sort_unstable_by(|a, b| {
                    result_iter
                        .target
                        .distance(a)
                        .cmp(&result_iter.target.distance(b))
                });

                deduplicated
            };

            assert_eq!(expected, result_iter.collect::<Vec<_>>());
        }

        QuickCheck::new().quickcheck(prop as fn(_))
    }

    #[derive(Debug, Clone)]
    struct Parallelism(NonZeroUsize);

    impl Arbitrary for Parallelism {
        fn arbitrary(g: &mut Gen) -> Self {
            Parallelism(NonZeroUsize::new(g.gen_range(1..10)).unwrap())
        }
    }

    #[derive(Debug, Clone)]
    struct NumResults(NonZeroUsize);

    impl Arbitrary for NumResults {
        fn arbitrary(g: &mut Gen) -> Self {
            NumResults(NonZeroUsize::new(g.gen_range(1..K_VALUE.get())).unwrap())
        }
    }

    impl Arbitrary for ClosestPeersIterConfig {
        fn arbitrary(g: &mut Gen) -> Self {
            ClosestPeersIterConfig {
                parallelism: Parallelism::arbitrary(g).0,
                num_results: NumResults::arbitrary(g).0,
                peer_timeout: Duration::from_secs(1),
            }
        }
    }

    #[test]
    fn s_kademlia_disjoint_paths() {
        let now = Instant::now();
        let target: KeyBytes = Key::from(PeerId::random()).into();

        let mut pool = [0; 12]
            .iter()
            .map(|_| Key::from(PeerId::random()))
            .collect::<Vec<_>>();

        pool.sort_unstable_by_key(|a| target.distance(a));

        let known_closest_peers = pool.split_off(pool.len() - 3);

        let config = ClosestPeersIterConfig {
            parallelism: NonZeroUsize::new(3).unwrap(),
            num_results: NonZeroUsize::new(3).unwrap(),
            ..ClosestPeersIterConfig::default()
        };

        let mut peers_iter =
            ClosestDisjointPeersIter::with_config(config, target, known_closest_peers.clone());

        ////////////////////////////////////////////////////////////////////////
        // First round.

        for _ in 0..3 {
            if let PeersIterState::Waiting(Some(Cow::Owned(peer))) = peers_iter.next(now) {
                assert!(known_closest_peers.contains(&Key::from(peer)));
            } else {
                panic!("Expected iterator to return peer to query.");
            }
        }

        assert_eq!(PeersIterState::WaitingAtCapacity, peers_iter.next(now),);

        let response_2 = pool.split_off(pool.len() - 3);
        let response_3 = pool.split_off(pool.len() - 3);
        // Keys are closer than any of the previous two responses from honest
        // node 1 and 2.
        let malicious_response_1 = pool.split_off(pool.len() - 3);

        // Response from malicious peer 1.
        peers_iter.on_success(
            known_closest_peers[0].preimage(),
            malicious_response_1
                .clone()
                .into_iter()
                .map(|k| *k.preimage()),
        );

        // Response from peer 2.
        peers_iter.on_success(
            known_closest_peers[1].preimage(),
            response_2.clone().into_iter().map(|k| *k.preimage()),
        );

        // Response from peer 3.
        peers_iter.on_success(
            known_closest_peers[2].preimage(),
            response_3.clone().into_iter().map(|k| *k.preimage()),
        );

        ////////////////////////////////////////////////////////////////////////
        // Second round.

        let mut next_to_query = vec![];
        for _ in 0..3 {
            if let PeersIterState::Waiting(Some(Cow::Owned(peer))) = peers_iter.next(now) {
                next_to_query.push(peer)
            } else {
                panic!("Expected iterator to return peer to query.");
            }
        }

        // Expect a peer from each disjoint path.
        assert!(next_to_query.contains(malicious_response_1[0].preimage()));
        assert!(next_to_query.contains(response_2[0].preimage()));
        assert!(next_to_query.contains(response_3[0].preimage()));

        for peer in next_to_query {
            peers_iter.on_success(&peer, vec![]);
        }

        // Mark all remaining peers as succeeded.
        for _ in 0..6 {
            if let PeersIterState::Waiting(Some(Cow::Owned(peer))) = peers_iter.next(now) {
                peers_iter.on_success(&peer, vec![]);
            } else {
                panic!("Expected iterator to return peer to query.");
            }
        }

        assert_eq!(PeersIterState::Finished, peers_iter.next(now),);

        let final_peers: Vec<_> = peers_iter.into_result().collect();

        // Expect final result to contain peer from each disjoint path, even
        // though not all are among the best ones.
        assert!(final_peers.contains(malicious_response_1[0].preimage()));
        assert!(final_peers.contains(response_2[0].preimage()));
        assert!(final_peers.contains(response_3[0].preimage()));
    }

    #[derive(Clone)]
    struct Graph(HashMap<PeerId, Peer>);

    impl std::fmt::Debug for Graph {
        fn fmt(&self, fmt: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            fmt.debug_list().entries(self.0.keys()).finish()
        }
    }

    impl Arbitrary for Graph {
        fn arbitrary(g: &mut Gen) -> Self {
            let mut peer_ids = random_peers(g.gen_range(K_VALUE.get()..200), g)
                .into_iter()
                .map(|peer_id| (peer_id, Key::from(peer_id)))
                .collect::<Vec<_>>();

            // Make each peer aware of its direct neighborhood.
            let mut peers = peer_ids
                .clone()
                .into_iter()
                .map(|(peer_id, key)| {
                    peer_ids.sort_unstable_by_key(|(_, a)| key.distance(a));

                    assert_eq!(peer_id, peer_ids[0].0);

                    let known_peers = peer_ids
                        .iter()
                        // Skip itself.
                        .skip(1)
                        .take(K_VALUE.get())
                        .cloned()
                        .collect::<Vec<_>>();

                    (peer_id, Peer { known_peers })
                })
                .collect::<HashMap<_, _>>();

            // Make each peer aware of a random set of other peers within the graph.
            for (peer_id, peer) in peers.iter_mut() {
                g.shuffle(&mut peer_ids);

                let num_peers = g.gen_range(K_VALUE.get()..peer_ids.len() + 1);
                let mut random_peer_ids = g
                    .choose_multiple(&peer_ids, num_peers)
                    // Make sure not to include itself.
                    .filter(|(id, _)| peer_id != id)
                    .cloned()
                    .collect::<Vec<_>>();

                peer.known_peers.append(&mut random_peer_ids);
                peer.known_peers = std::mem::take(&mut peer.known_peers)
                    // Deduplicate peer ids.
                    .into_iter()
                    .collect::<HashSet<_>>()
                    .into_iter()
                    .collect();
            }

            Graph(peers)
        }
    }

    impl Graph {
        fn get_closest_peer(&self, target: &KeyBytes) -> PeerId {
            *self
                .0
                .keys()
                .map(|peer_id| (target.distance(&Key::from(*peer_id)), peer_id))
                .fold(None, |acc, (distance_b, peer_id_b)| match acc {
                    None => Some((distance_b, peer_id_b)),
                    Some((distance_a, peer_id_a)) => {
                        if distance_a < distance_b {
                            Some((distance_a, peer_id_a))
                        } else {
                            Some((distance_b, peer_id_b))
                        }
                    }
                })
                .expect("Graph to have at least one peer.")
                .1
        }
    }

    #[derive(Debug, Clone)]
    struct Peer {
        known_peers: Vec<(PeerId, Key<PeerId>)>,
    }

    impl Peer {
        fn get_closest_peers(&mut self, target: &KeyBytes) -> Vec<PeerId> {
            self.known_peers
                .sort_unstable_by_key(|(_, a)| target.distance(a));

            self.known_peers
                .iter()
                .take(K_VALUE.get())
                .map(|(id, _)| id)
                .cloned()
                .collect()
        }
    }

    enum PeerIterator {
        Disjoint(ClosestDisjointPeersIter),
        Closest(ClosestPeersIter),
    }

    impl PeerIterator {
        fn next(&mut self, now: Instant) -> PeersIterState<'_> {
            match self {
                PeerIterator::Disjoint(iter) => iter.next(now),
                PeerIterator::Closest(iter) => iter.next(now),
            }
        }

        fn on_success(&mut self, peer: &PeerId, closer_peers: Vec<PeerId>) {
            match self {
                PeerIterator::Disjoint(iter) => iter.on_success(peer, closer_peers),
                PeerIterator::Closest(iter) => iter.on_success(peer, closer_peers),
            };
        }

        fn into_result(self) -> Vec<PeerId> {
            match self {
                PeerIterator::Disjoint(iter) => iter.into_result().collect(),
                PeerIterator::Closest(iter) => iter.into_result().collect(),
            }
        }
    }

    /// Ensure [`ClosestPeersIter`] and [`ClosestDisjointPeersIter`] yield same closest peers.
    #[test]
    fn closest_and_disjoint_closest_yield_same_result() {
        fn prop(
            target: Target,
            graph: Graph,
            parallelism: Parallelism,
            num_results: NumResults,
        ) -> TestResult {
            if parallelism.0 > num_results.0 {
                return TestResult::discard();
            }

            let target: KeyBytes = target.0;
            let closest_peer = graph.get_closest_peer(&target);

            let mut known_closest_peers = graph
                .0
                .iter()
                .take(K_VALUE.get())
                .map(|(key, _peers)| Key::from(*key))
                .collect::<Vec<_>>();
            known_closest_peers.sort_unstable_by_key(|a| target.distance(a));

            let cfg = ClosestPeersIterConfig {
                parallelism: parallelism.0,
                num_results: num_results.0,
                ..ClosestPeersIterConfig::default()
            };

            let closest = drive_to_finish(
                PeerIterator::Closest(ClosestPeersIter::with_config(
                    cfg.clone(),
                    target,
                    known_closest_peers.clone(),
                )),
                graph.clone(),
                &target,
            );

            let disjoint = drive_to_finish(
                PeerIterator::Disjoint(ClosestDisjointPeersIter::with_config(
                    cfg,
                    target,
                    known_closest_peers.clone(),
                )),
                graph,
                &target,
            );

            assert!(
                closest.contains(&closest_peer),
                "Expected `ClosestPeersIter` to find closest peer.",
            );
            assert!(
                disjoint.contains(&closest_peer),
                "Expected `ClosestDisjointPeersIter` to find closest peer.",
            );

            assert!(
                closest.len() == num_results.0.get(),
                "Expected `ClosestPeersIter` to find `num_results` closest \
                 peers."
            );
            assert!(
                disjoint.len() >= num_results.0.get(),
                "Expected `ClosestDisjointPeersIter` to find at least \
                 `num_results` closest peers."
            );

            if closest.len() > disjoint.len() {
                let closest_only = closest.difference(&disjoint).collect::<Vec<_>>();

                panic!(
                    "Expected `ClosestDisjointPeersIter` to find all peers \
                     found by `ClosestPeersIter`, but it did not find {closest_only:?}.",
                );
            };

            TestResult::passed()
        }

        fn drive_to_finish(
            mut iter: PeerIterator,
            mut graph: Graph,
            target: &KeyBytes,
        ) -> HashSet<PeerId> {
            let now = Instant::now();
            loop {
                match iter.next(now) {
                    PeersIterState::Waiting(Some(peer_id)) => {
                        let peer_id = peer_id.clone().into_owned();
                        let closest_peers =
                            graph.0.get_mut(&peer_id).unwrap().get_closest_peers(target);
                        iter.on_success(&peer_id, closest_peers);
                    }
                    PeersIterState::WaitingAtCapacity | PeersIterState::Waiting(None) => {
                        panic!("There is never more than one request in flight.")
                    }
                    PeersIterState::Finished => break,
                }
            }

            let mut result = iter
                .into_result()
                .into_iter()
                .map(Key::from)
                .collect::<Vec<_>>();
            result.sort_unstable_by_key(|a| target.distance(a));
            result.into_iter().map(|k| k.into_preimage()).collect()
        }

        QuickCheck::new()
            .tests(10)
            .quickcheck(prop as fn(_, _, _, _) -> _)
    }

    #[test]
    fn failure_can_not_overwrite_previous_success() {
        let now = Instant::now();
        let peer = PeerId::random();
        let mut iter = ClosestDisjointPeersIter::new(
            Key::from(PeerId::random()).into(),
            iter::once(Key::from(peer)),
        );

        assert!(matches!(iter.next(now), PeersIterState::Waiting(Some(_))));

        // Expect peer to be marked as succeeded.
        assert!(iter.on_success(&peer, iter::empty()));
        assert_eq!(
            iter.contacted_peers.get(&peer),
            Some(&PeerState {
                initiated_by: IteratorIndex(0),
                response: ResponseState::Succeeded,
            })
        );

        // Expect peer to stay marked as succeeded.
        assert!(!iter.on_failure(&peer));
        assert_eq!(
            iter.contacted_peers.get(&peer),
            Some(&PeerState {
                initiated_by: IteratorIndex(0),
                response: ResponseState::Succeeded,
            })
        );
    }
    // [fix, KAD-10] regression test: a reply that reaches a peer whose owning path has finished is still recorded,
    // so a path that reaches the peer later takes the outcome instead of waiting for a request that is no longer out.
    #[test]
    fn outcome_recorded_when_owner_finished() {
        let now = Instant::now();
        let target: KeyBytes = Key::from(PeerId::random()).into();
        // D closest to the target, then A, then B.
        let mut peers: Vec<PeerId> = (0..3).map(|_| PeerId::random()).collect();
        peers.sort_unstable_by_key(|p| target.distance(&Key::from(*p)));
        let (d, a, b) = (peers[0], peers[1], peers[2]);
        let config = ClosestPeersIterConfig {
            parallelism: NonZeroUsize::new(2).unwrap(),
            num_results: NonZeroUsize::new(2).unwrap(),
            peer_timeout: Duration::from_secs(10),
        };
        let mut iter = ClosestDisjointPeersIter::with_config(config, target, [a, b].into_iter().map(Key::from));

        // Path 0 contacts A; path 1 joins A and contacts B.
        assert!(matches!(iter.next(now), PeersIterState::Waiting(Some(p)) if *p == a));
        assert!(matches!(iter.next(now), PeersIterState::Waiting(Some(p)) if *p == b));
        // A answers with D: only path 0 learns D, and contacts it.
        assert!(iter.on_success(&a, [d]));
        assert!(matches!(iter.next(now), PeersIterState::Waiting(Some(p)) if *p == d));
        // Path 0 finishes before D answers; D's reply is taken by no path.
        assert!(!iter.finish_paths([a].iter()));
        assert!(!iter.on_success(&d, iter::empty()));
        assert_eq!(iter.contacted_peers.get(&d).map(|s| &s.response), Some(&ResponseState::Succeeded));
        // B answers with D: path 1 reaches D, takes the recorded outcome, and the lookup finishes.
        assert!(iter.on_success(&b, [d]));
        assert!(matches!(iter.next(now), PeersIterState::Finished));
    }
}
