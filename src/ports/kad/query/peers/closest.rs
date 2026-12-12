//! Port of rust-libp2p `protocols/kad/src/query/peers/closest.rs` (pinned: third_party/libp2p-kad.lock).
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

use std::{
    collections::btree_map::{BTreeMap, Entry},
    num::NonZeroUsize,
    time::Duration,
};

use crate::ports::kad::shims::web_time::Instant;

use super::*;
use crate::ports::kad::{
    ALPHA_VALUE, K_VALUE,
    kbucket::{Distance, Key, KeyBytes},
};

pub(crate) mod disjoint;
use crate::ports::kad::kbucket::{axiom_distance_obeys_cmp, axiom_dist_val_injective}; // [port, K2]
use crate::ports::kad::shims::std_specs::abort; // [port, K2]
use crate::ports::kad::shims::web_time::{bounded_dur, instant_add_ok}; // [port, K2]
use vstd::prelude::*; // [port, K2]
#[allow(unused_imports)]
use vstd::std_specs::iter::IteratorSpec; // [port, K3]
use crate::protocol::Kademlia::types as spec; // [port, K3]
use crate::ports::kad::kbucket::{kb_of, kb_dist, dist_val}; // [port, K3]
use crate::ports::kad::shims::libp2p_identity::peer_bytes; // [port, K3]
use crate::ports::kad::surface::views::peer_rank; // [port, K3]

verus! { // [port, K2] the waiting counter, the progress counter, the result counter and the timeout

broadcast use { // [port, K2]
    axiom_distance_obeys_cmp, axiom_dist_val_injective, crate::ports::hash_wf::group_tables_wf}; // group_tables_wf: [trusted, Verus 0.2026.12] see ports/hash_wf.rs

/// A peer iterator for a dynamically changing list of peers, sorted by increasing
/// distance to a chosen target.
#[derive(Debug, Clone)]
pub struct ClosestPeersIter {
    config: ClosestPeersIterConfig,

    /// The target whose distance to any peer determines the position of
    /// the peer in the iterator.
    target: KeyBytes,

    /// The internal iterator state.
    state: State,

    /// The closest peers to the target, ordered by increasing distance.
    closest_peers: BTreeMap<Distance, Peer>,

    /// The number of peers for which the iterator is currently waiting for results.
    num_waiting: usize,
}

/// Configuration for a `ClosestPeersIter`.
#[derive(Debug, Clone)]
pub struct ClosestPeersIterConfig {
    /// Allowed level of parallelism.
    ///
    /// The `α` parameter in the Kademlia paper. The maximum number of peers that
    /// the iterator is allowed to wait for in parallel while iterating towards the closest
    /// nodes to a target. Defaults to `ALPHA_VALUE`.
    pub parallelism: NonZeroUsize,

    /// Number of results (closest peers) to search for.
    ///
    /// The number of closest peers for which the iterator must obtain successful results
    /// in order to finish successfully. Defaults to `K_VALUE`.
    pub num_results: NonZeroUsize,

    /// The timeout for a single peer.
    ///
    /// If a successful result is not reported for a peer within this timeout
    /// window, the iterator considers the peer unresponsive and will not wait for
    /// the peer when evaluating the termination conditions, until and unless a
    /// result is delivered. Defaults to `10` seconds.
    pub peer_timeout: Duration,
}

/// [port, K2] The peers the iterator is waiting for.
spec fn waiting_set(m: Map<Distance, Peer>) -> Set<Distance> {
    m.dom().filter(|d: Distance| m[d].state is Waiting)
}

/// [port, K2] An answer, a failure or a timeout removes a waiting peer from the waiting set.
proof fn lemma_unwaited(m: Map<Distance, Peer>, k: Distance, p: Peer)
    requires m.contains_key(k), m[k].state is Waiting, !(p.state is Waiting),
    ensures
        waiting_set(m).len() >= 1,
        waiting_set(m.insert(k, p)).len() == waiting_set(m).len() - 1,
{
    assert(waiting_set(m).contains(k));
    assert(waiting_set(m.insert(k, p)) =~= waiting_set(m).remove(k));
}

/// [port, K2] Contacting a peer adds it to the waiting set.
proof fn lemma_waited(m: Map<Distance, Peer>, k: Distance, p: Peer)
    requires m.contains_key(k), !(m[k].state is Waiting), p.state is Waiting,
    ensures waiting_set(m.insert(k, p)).len() == waiting_set(m).len() + 1,
{
    assert(!waiting_set(m).contains(k));
    assert(waiting_set(m.insert(k, p)) =~= waiting_set(m).insert(k));
}

/// [port, K2] A write that keeps a peer waiting or not waiting keeps the waiting set.
proof fn lemma_same_waiting(m: Map<Distance, Peer>, k: Distance, p: Peer)
    requires m.contains_key(k) ==> (m[k].state is Waiting <==> p.state is Waiting),
        !m.contains_key(k) ==> !(p.state is Waiting),
    ensures waiting_set(m.insert(k, p)) == waiting_set(m),
{
    assert(waiting_set(m.insert(k, p)) =~= waiting_set(m));
}

/// [port, K3] An entry's key is its peer's hash, and the entry sits at its distance from the target.
spec fn entry_ok(d: Distance, p: Peer, t: KeyBytes) -> bool {
    &&& p.key.spec_bytes() == kb_of(peer_bytes(p.key.spec_preimage()))
    &&& dist_val(d) == kb_dist(t, p.key.spec_bytes())
}

/// [port, K3] The spec's state of a candidate.
spec fn cand_of(s: PeerState) -> spec::Cand {
    match s {
        PeerState::NotContacted => spec::Cand::NotContacted,
        PeerState::Waiting(_) => spec::Cand::Waiting,
        PeerState::Unresponsive => spec::Cand::Unresponsive,
        PeerState::Failed => spec::Cand::Failed,
        PeerState::Succeeded => spec::Cand::Succeeded,
    }
}

/// [port, K3] The peer an entry holds, as the spec's rank.
spec fn rank_of_entry(p: Peer) -> spec::PeerId { peer_rank(p.key.spec_preimage()) }

/// [port, K3] The candidates: each entry's peer with its state.
spec fn cands_of(m: Map<Distance, Peer>) -> Map<spec::PeerId, spec::Cand> {
    Map::new(m.dom().map(|d: Distance| rank_of_entry(m[d])),
        |r: spec::PeerId| cand_of(m[choose|d: Distance| #[trigger] m.contains_key(d) && rank_of_entry(m[d]) == r].state))
}

/// [port, K3] Two entries with the same peer are the same entry.
proof fn lemma_entry_inj(d1: Distance, p1: Peer, d2: Distance, p2: Peer, t: KeyBytes)
    requires entry_ok(d1, p1, t), entry_ok(d2, p2, t), rank_of_entry(p1) == rank_of_entry(p2),
    ensures d1 == d2,
{
    broadcast use crate::ports::kad::surface::views::axiom_views_injective,
        crate::ports::kad::shims::libp2p_identity::axiom_peer_bytes_injective;
    assert(peer_bytes(p1.key.spec_preimage()) == peer_bytes(p2.key.spec_preimage()));
}

/// [port, K3] Writing an entry's state writes its candidate's.
proof fn lemma_cands_write(m: Map<Distance, Peer>, t: KeyBytes, d: Distance, p: Peer)
    requires
        forall|e: Distance| #[trigger] m.contains_key(e) ==> entry_ok(e, m[e], t),
        entry_ok(d, p, t),
        m.contains_key(d) ==> rank_of_entry(m[d]) == rank_of_entry(p),
    ensures
        cands_of(m.insert(d, p)) == cands_of(m).insert(rank_of_entry(p), cand_of(p.state)),
        !m.contains_key(d) ==> !cands_of(m).contains_key(rank_of_entry(p)),
{
    let m2 = m.insert(d, p);
    let r = rank_of_entry(p);
    assert forall|x: spec::PeerId| #[trigger] cands_of(m2).contains_key(x)
        <==> cands_of(m).insert(r, cand_of(p.state)).contains_key(x) by {
        if cands_of(m2).contains_key(x) && x != r {
            let e = choose|e: Distance| #[trigger] m2.contains_key(e) && rank_of_entry(m2[e]) == x;
            assert(e != d);
            assert(m.dom().map(|d: Distance| rank_of_entry(m[d])).contains(x)) by { assert(m.contains_key(e)); }
        }
        if cands_of(m).contains_key(x) && x != r {
            let e = choose|e: Distance| #[trigger] m.contains_key(e) && rank_of_entry(m[e]) == x;
            if e == d { assert(rank_of_entry(m[d]) == r); }
            assert(m2.dom().map(|d: Distance| rank_of_entry(m2[d])).contains(x)) by { assert(m2.contains_key(e)); }
        }
        if x == r {
            assert(m2.dom().map(|d: Distance| rank_of_entry(m2[d])).contains(r)) by { assert(m2.contains_key(d)); }
        }
    }
    assert forall|x: spec::PeerId| #[trigger] cands_of(m2).contains_key(x)
        implies cands_of(m2)[x] == cands_of(m).insert(r, cand_of(p.state))[x] by {
        let e2 = choose|e: Distance| #[trigger] m2.contains_key(e) && rank_of_entry(m2[e]) == x;
        if x == r {
            if e2 != d { lemma_entry_inj(e2, m2[e2], d, p, t); }
        } else {
            assert(e2 != d);
            let e1 = choose|e: Distance| #[trigger] m.contains_key(e) && rank_of_entry(m[e]) == x;
            lemma_entry_inj(e1, m[e1], e2, m[e2], t);
        }
    }
    assert(cands_of(m2) =~= cands_of(m).insert(r, cand_of(p.state)));
    if !m.contains_key(d) && cands_of(m).contains_key(r) {
        let e = choose|e: Distance| #[trigger] m.contains_key(e) && rank_of_entry(m[e]) == r;
        lemma_entry_inj(e, m[e], d, p, t);
    }
}

/// [port, K3] The entry at the distance a peer's key has from the target is that peer's.
proof fn lemma_peer_at(m: Map<Distance, Peer>, t: KeyBytes, peer: PeerId, d: Distance)
    requires
        forall|e: Distance| #[trigger] m.contains_key(e) ==> entry_ok(e, m[e], t),
        dist_val(d) == kb_dist(kb_of(peer_bytes(peer)), t),
    ensures
        m.contains_key(d) ==> rank_of_entry(m[d]) == peer_rank(peer)
            && cands_of(m).contains_key(peer_rank(peer)) && cands_of(m)[peer_rank(peer)] == cand_of(m[d].state),
        cands_of(m).contains_key(peer_rank(peer)) ==> m.contains_key(d),
{
    broadcast use crate::ports::kad::kbucket::axiom_kb_dist_symmetric, crate::ports::kad::kbucket::axiom_kb_dist_injective,
        crate::ports::kad::kbucket::axiom_kb_of_injective, crate::ports::kad::shims::libp2p_identity::axiom_peer_bytes_injective;
    if m.contains_key(d) {
        assert(entry_ok(d, m[d], t));
        assert(kb_dist(t, m[d].key.spec_bytes()) == kb_dist(t, kb_of(peer_bytes(peer))));
        assert(m[d].key.spec_bytes() == kb_of(peer_bytes(peer)));
        assert(peer_bytes(m[d].key.spec_preimage()) == peer_bytes(peer));
        assert(m.dom().map(|d: Distance| rank_of_entry(m[d])).contains(peer_rank(peer)));
        let e = choose|e: Distance| #[trigger] m.contains_key(e) && rank_of_entry(m[e]) == peer_rank(peer);
        lemma_entry_inj(e, m[e], d, m[d], t);
    }
    if cands_of(m).contains_key(peer_rank(peer)) {
        let e = choose|e: Distance| #[trigger] m.contains_key(e) && rank_of_entry(m[e]) == peer_rank(peer);
        assert(entry_ok(e, m[e], t));
        broadcast use crate::ports::kad::surface::views::axiom_views_injective;
        assert(peer_bytes(m[e].key.spec_preimage()) == peer_bytes(peer));
        assert(m[e].key.spec_preimage() == peer);
        crate::ports::kad::kbucket::axiom_dist_val_injective(e, d);
    }
}

/// [port, K3] An entry's candidate is its peer, in its state; the candidates are the entries' peers.
proof fn lemma_cands_at(m: Map<Distance, Peer>, t: KeyBytes, d: Distance)
    requires forall|e: Distance| #[trigger] m.contains_key(e) ==> entry_ok(e, m[e], t), m.contains_key(d),
    ensures
        cands_of(m).contains_key(rank_of_entry(m[d])),
        cands_of(m)[rank_of_entry(m[d])] == cand_of(m[d].state),
{
    assert(m.dom().map(|d: Distance| rank_of_entry(m[d])).contains(rank_of_entry(m[d])));
    let e = choose|e: Distance| #[trigger] m.contains_key(e) && rank_of_entry(m[e]) == rank_of_entry(m[d]);
    lemma_entry_inj(e, m[e], d, m[d], t);
}

proof fn lemma_cands_dom(m: Map<Distance, Peer>, r: spec::PeerId)
    requires cands_of(m).contains_key(r),
    ensures exists|e: Distance| #[trigger] m.contains_key(e) && rank_of_entry(m[e]) == r,
{
}

/// [port, K3] An entry's spec distance to the target is its distance key.
proof fn lemma_entry_dist(d: Distance, p: Peer, t: KeyBytes)
    requires entry_ok(d, p, t),
    ensures spec::dist(crate::ports::kad::surface::views::key_of_kb(t), rank_of_entry(p)) == dist_val(d),
{
    crate::ports::kad::surface::views::axiom_dist_kb(t, p.key.spec_preimage());
}

/// [port, K3] A peer that answered, failed or timed out.
spec fn resolved_state(s: PeerState) -> bool { s is Succeeded || s is Failed || s is Unresponsive }

/// [port, K3] `ks` lists the entries' distances, each once, increasing.
spec fn key_order(m: Map<Distance, Peer>, ks: Seq<Distance>) -> bool {
    &&& ks.to_set() == m.dom()
    &&& ks.no_duplicates()
    &&& forall|a: int, b: int| 0 <= a < b < ks.len() ==> dist_val(#[trigger] ks[a]) < dist_val(#[trigger] ks[b])
}

/// [port, K3] The answered entries among the first `i` in distance order.
spec fn answered_upto(m: Map<Distance, Peer>, ks: Seq<Distance>, i: int) -> Set<Distance> {
    ks.take(i).to_set().filter(|e: Distance| m[e].state is Succeeded)
}

/// [port, K3] One more entry in distance order: the answered set grows by it if it answered.
proof fn lemma_answered_step(m0: Map<Distance, Peer>, m1: Map<Distance, Peer>, ks: Seq<Distance>, i: int)
    requires
        ks.no_duplicates(), 0 <= i < ks.len(),
        forall|j: int| 0 <= j < i ==> m1[#[trigger] ks[j]] == m0[ks[j]],
    ensures
        answered_upto(m1, ks, i + 1) == (if m1[ks[i]].state is Succeeded { answered_upto(m0, ks, i).insert(ks[i]) }
            else { answered_upto(m0, ks, i) }),
        !answered_upto(m0, ks, i).contains(ks[i]),
{
    assert(ks.take(i + 1) =~= ks.take(i).push(ks[i]));
    assert forall|e: Distance| #[trigger] ks.take(i).to_set().contains(e) implies m1[e] == m0[e] && e != ks[i] by {
        let j = choose|j: int| 0 <= j < ks.take(i).len() && #[trigger] ks.take(i)[j] == e;
        assert(ks[j] == e);
    }
    let a1 = answered_upto(m1, ks, i + 1);
    let a0 = answered_upto(m0, ks, i);
    assert forall|e: Distance| #[trigger] a1.contains(e) <==> (if m1[ks[i]].state is Succeeded { a0.insert(ks[i]) } else { a0 }).contains(e) by {
        assert(ks.take(i + 1).to_set().contains(e) <==> (ks.take(i).to_set().contains(e) || e == ks[i])) by {
            if ks.take(i + 1).to_set().contains(e) {
                let j = choose|j: int| 0 <= j < ks.take(i + 1).len() && #[trigger] ks.take(i + 1)[j] == e;
                if j < i { assert(ks.take(i)[j] == e); }
            }
            if ks.take(i).to_set().contains(e) {
                let j = choose|j: int| 0 <= j < ks.take(i).len() && #[trigger] ks.take(i)[j] == e;
                assert(ks.take(i + 1)[j] == e);
            }
            if e == ks[i] { assert(ks.take(i + 1)[i] == e); }
        }
    }
    assert(a1 =~= (if m1[ks[i]].state is Succeeded { a0.insert(ks[i]) } else { a0 }));
}

/// [port, K3] The answered entries of `ks`, in order.
spec fn answered_seq(m: Map<Distance, Peer>, ks: Seq<Distance>) -> Seq<Distance>
    decreases ks.len(),
{
    if ks.len() == 0 { Seq::empty() }
    else if m[ks.last()].state is Succeeded { answered_seq(m, ks.drop_last()).push(ks.last()) }
    else { answered_seq(m, ks.drop_last()) }
}

proof fn lemma_answered_seq(m: Map<Distance, Peer>, ks: Seq<Distance>)
    requires ks.no_duplicates(), forall|a: int, b: int| 0 <= a < b < ks.len() ==> dist_val(#[trigger] ks[a]) < dist_val(#[trigger] ks[b]),
    ensures
        answered_seq(m, ks).no_duplicates(),
        forall|a: int, b: int| 0 <= a < b < answered_seq(m, ks).len() ==>
            dist_val(#[trigger] answered_seq(m, ks)[a]) < dist_val(#[trigger] answered_seq(m, ks)[b]),
        forall|e: Distance| #[trigger] answered_seq(m, ks).contains(e) <==> (ks.contains(e) && m[e].state is Succeeded),
    decreases ks.len(),
{
    if ks.len() > 0 {
        let k2 = ks.drop_last();
        assert forall|a: int, b: int| 0 <= a < b < k2.len() implies dist_val(#[trigger] k2[a]) < dist_val(#[trigger] k2[b]) by {
            assert(k2[a] == ks[a] && k2[b] == ks[b]);
        }
        assert(k2.no_duplicates()) by {
            assert forall|a: int, b: int| 0 <= a < k2.len() && 0 <= b < k2.len() && a != b implies k2[a] != k2[b] by {
                assert(k2[a] == ks[a] && k2[b] == ks[b]);
            }
        }
        lemma_answered_seq(m, k2);
        let w = answered_seq(m, k2);
        let l = ks.last();
        assert forall|e: Distance| #[trigger] k2.contains(e) implies ks.contains(e) && dist_val(e) < dist_val(l) by {
            let j = choose|j: int| 0 <= j < k2.len() && #[trigger] k2[j] == e;
            assert(ks[j] == e);
        }
        assert forall|e: Distance| #[trigger] ks.contains(e) && e != l implies k2.contains(e) by {
            let j = choose|j: int| 0 <= j < ks.len() && #[trigger] ks[j] == e;
            assert(j != ks.len() - 1);
            assert(k2[j] == e);
        }
        if m[l].state is Succeeded {
            let wp = w.push(l);
            assert forall|e: Distance| #[trigger] w.contains(e) implies dist_val(e) < dist_val(l) by { assert(k2.contains(e)); }
            assert forall|a: int, b: int| 0 <= a < b < wp.len() implies dist_val(#[trigger] wp[a]) < dist_val(#[trigger] wp[b]) by {
                if b < w.len() { assert(wp[a] == w[a] && wp[b] == w[b]); }
                else { assert(wp[a] == w[a]); assert(w.contains(w[a])); }
            }
            assert(wp.no_duplicates()) by {
                assert forall|a: int, b: int| 0 <= a < wp.len() && 0 <= b < wp.len() && a != b implies wp[a] != wp[b] by {
                    if a < w.len() && b < w.len() { assert(wp[a] == w[a] && wp[b] == w[b]); }
                    else if a < w.len() { assert(w.contains(wp[a])); }
                    else { assert(w.contains(wp[b])); }
                }
            }
            assert forall|e: Distance| #[trigger] wp.contains(e) <==> (ks.contains(e) && m[e].state is Succeeded) by {
                if wp.contains(e) && e != l {
                    let j = choose|j: int| 0 <= j < wp.len() && #[trigger] wp[j] == e;
                    assert(w[j] == e); assert(w.contains(e));
                }
                if ks.contains(e) && m[e].state is Succeeded && e != l {
                    assert(k2.contains(e)); assert(w.contains(e));
                    let j = choose|j: int| 0 <= j < w.len() && #[trigger] w[j] == e;
                    assert(wp[j] == e);
                }
                if e == l { assert(wp[w.len() as int] == l); assert(ks[ks.len() - 1] == l); }
            }
        } else {
            assert forall|e: Distance| #[trigger] w.contains(e) <==> (ks.contains(e) && m[e].state is Succeeded) by {
                if ks.contains(e) && e != l { assert(k2.contains(e)); }
                if w.contains(e) { assert(k2.contains(e)); }
            }
        }
    }
}

/// [port, K3] The lookup's result (`into_result`): the first `n` answered entries in distance order, read as peers.
spec fn result_of(m: Map<Distance, Peer>, ks: Seq<Distance>, n: nat) -> Seq<spec::PeerId> {
    let a = answered_seq(m, ks);
    (if a.len() <= n { a } else { a.take(n as int) }).map_values(|e: Distance| rank_of_entry(m[e]))
}

/// [port, K3] Among the answered candidates, the `i`-th in distance order has exactly `i` nearer.
proof fn lemma_rank_answered(m: Map<Distance, Peer>, t: KeyBytes, a: Seq<Distance>, succ: Set<spec::PeerId>, i: int)
    requires
        forall|e: Distance| #[trigger] m.contains_key(e) ==> entry_ok(e, m[e], t),
        forall|e: Distance| #[trigger] a.contains(e) ==> m.contains_key(e),
        forall|x: int, y: int| 0 <= x < y < a.len() ==> dist_val(#[trigger] a[x]) < dist_val(#[trigger] a[y]),
        forall|x: spec::PeerId| #[trigger] succ.contains(x) <==> exists|j: int| 0 <= j < a.len() && #[trigger] rank_of_entry(m[a[j]]) == x,
        0 <= i < a.len(),
    ensures crate::protocol::Kademlia::lookup_defs::rank(succ, crate::ports::kad::surface::views::key_of_kb(t), rank_of_entry(m[a[i]])) == i,
{
    let key = crate::ports::kad::surface::views::key_of_kb(t);
    let f = |e: Distance| rank_of_entry(m[e]);
    let nearer = succ.filter(|q: spec::PeerId| spec::dist(key, q) < spec::dist(key, f(a[i])));
    let first = a.take(i).map_values(f);
    assert(a.contains(a[i]));
    lemma_entry_dist(a[i], m[a[i]], t);
    assert forall|q: spec::PeerId| #[trigger] nearer.contains(q) <==> first.to_set().contains(q) by {
        if nearer.contains(q) {
            let j = choose|j: int| 0 <= j < a.len() && #[trigger] rank_of_entry(m[a[j]]) == q;
            assert(a.contains(a[j]));
            lemma_entry_dist(a[j], m[a[j]], t);
            if j > i { assert(dist_val(a[i]) < dist_val(a[j])); }
            assert(first[j] == q);
        }
        if first.to_set().contains(q) {
            let j = choose|j: int| 0 <= j < first.len() && #[trigger] first[j] == q;
            assert(f(a[j]) == q);
            assert(a.contains(a[j]));
            lemma_entry_dist(a[j], m[a[j]], t);
            assert(dist_val(a[j]) < dist_val(a[i]));
            assert(succ.contains(q));
        }
    }
    assert(nearer =~= first.to_set());
    assert(first.no_duplicates()) by {
        assert forall|x: int, y: int| 0 <= x < first.len() && 0 <= y < first.len() && x != y implies first[x] != first[y] by {
            assert(first[x] == f(a[x]) && first[y] == f(a[y]));
            assert(a.contains(a[x]) && a.contains(a[y]));
            if f(a[x]) == f(a[y]) { lemma_entry_inj(a[x], m[a[x]], a[y], m[a[y]], t); }
            if x < y { assert(dist_val(a[x]) < dist_val(a[y])); } else { assert(dist_val(a[y]) < dist_val(a[x])); }
        }
    }
    first.unique_seq_to_set();
}

/// [port, K3] The lookup's result is the spec's `closest_set`: the answered peers with fewer than `n` answered
/// peers nearer.
proof fn lemma_result_closest(m: Map<Distance, Peer>, t: KeyBytes, ks: Seq<Distance>, n: nat)
    requires
        forall|e: Distance| #[trigger] m.contains_key(e) ==> entry_ok(e, m[e], t),
        key_order(m, ks),
    ensures
        result_of(m, ks, n).no_duplicates(),
        crate::protocol::Kademlia::lookup_defs::closest_set(cands_of(m), n, crate::ports::kad::surface::views::key_of_kb(t),
            result_of(m, ks, n).to_set()),
{
    use crate::protocol::Kademlia::lookup_defs::{succeeded, rank};
    let key = crate::ports::kad::surface::views::key_of_kb(t);
    let c = cands_of(m);
    let a = answered_seq(m, ks);
    lemma_answered_seq(m, ks);
    let f = |e: Distance| rank_of_entry(m[e]);
    let pre = if a.len() <= n { a } else { a.take(n as int) };
    let res = result_of(m, ks, n);
    let succ = succeeded(c);
    assert forall|e: Distance| #[trigger] a.contains(e) implies m.contains_key(e) && m[e].state is Succeeded by {
        assert(ks.to_set().contains(e));
    }
    // the ranks of answered entries are distinct, and they are the answered candidates
    assert forall|i: int, j: int| 0 <= i < a.len() && 0 <= j < a.len() && #[trigger] f(a[i]) == #[trigger] f(a[j]) implies i == j by {
        assert(a.contains(a[i]) && a.contains(a[j]));
        lemma_entry_inj(a[i], m[a[i]], a[j], m[a[j]], t);
    }
    assert forall|x: spec::PeerId| #[trigger] succ.contains(x) <==> exists|i: int| 0 <= i < a.len() && #[trigger] rank_of_entry(m[a[i]]) == x by {
        if succ.contains(x) {
            lemma_cands_dom(m, x);
            let e = choose|e: Distance| #[trigger] m.contains_key(e) && rank_of_entry(m[e]) == x;
            lemma_cands_at(m, t, e);
            assert(ks.to_set().contains(e));
            assert(a.contains(e));
            let i = choose|i: int| 0 <= i < a.len() && a[i] == e;
            assert(rank_of_entry(m[a[i]]) == x);
        }
        if exists|i: int| 0 <= i < a.len() && #[trigger] rank_of_entry(m[a[i]]) == x {
            let i = choose|i: int| 0 <= i < a.len() && #[trigger] rank_of_entry(m[a[i]]) == x;
            assert(a.contains(a[i]));
            lemma_cands_at(m, t, a[i]);
        }
    }
    // the answered candidates nearer than the `i`-th answered one are the first `i`
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] rank(succ, key, f(a[i])) == i by {
        lemma_rank_answered(m, t, a, succ, i);
    }
    assert(res.no_duplicates()) by {
        assert forall|x: int, y: int| 0 <= x < res.len() && 0 <= y < res.len() && x != y implies res[x] != res[y] by {
            assert(res[x] == f(a[x]) && res[y] == f(a[y]));
        }
    }
    let target = succ.filter(|p: spec::PeerId| rank(succ, key, p) < n);
    assert forall|x: spec::PeerId| #[trigger] res.to_set().contains(x) <==> target.contains(x) by {
        if res.to_set().contains(x) {
            let j = choose|j: int| 0 <= j < res.len() && #[trigger] res[j] == x;
            assert(res[j] == f(a[j]));
            assert(rank(succ, key, f(a[j])) == j);
        }
        if target.contains(x) {
            let j = choose|j: int| 0 <= j < a.len() && #[trigger] rank_of_entry(m[a[j]]) == x;
            assert(rank(succ, key, f(a[j])) == j);
            assert(res[j] == x);
        }
    }
    assert(res.to_set() =~= target);
}

/// [port, K3] `next` finished by counting: up to the `i`-th entry in distance order every entry is resolved, and at
/// least `n` of them answered. The lookup may finish (the spec's `ready`, its second case).
proof fn lemma_ready_counted(m: Map<Distance, Peer>, t: KeyBytes, ks: Seq<Distance>, i: int, n: nat)
    requires
        forall|e: Distance| #[trigger] m.contains_key(e) ==> entry_ok(e, m[e], t),
        key_order(m, ks), 0 <= i < ks.len(),
        forall|j: int| 0 <= j <= i ==> resolved_state(m[#[trigger] ks[j]].state),
        answered_upto(m, ks, i + 1).len() >= n,
    ensures crate::protocol::Kademlia::lookup_defs::ready(cands_of(m), n, crate::ports::kad::surface::views::key_of_kb(t)),
{
    let key = crate::ports::kad::surface::views::key_of_kb(t);
    let c = cands_of(m);
    let d0 = dist_val(ks[i]);
    let vs = answered_upto(m, ks, i + 1);
    let f = |e: Distance| rank_of_entry(m[e]);
    let rs = vs.map(f);
    assert forall|e: Distance| #[trigger] vs.contains(e) implies m.contains_key(e)
        && exists|j: int| 0 <= j <= i && #[trigger] ks[j] == e by {
        assert(ks.take(i + 1).to_set().contains(e));
        let j = choose|j: int| 0 <= j < ks.take(i + 1).len() && #[trigger] ks.take(i + 1)[j] == e;
        assert(ks[j] == e);
        assert(ks.to_set().contains(e));
    }
    assert(vs.injective_on(f)) by {
        assert forall|e1: Distance, e2: Distance| vs.contains(e1) && vs.contains(e2) && #[trigger] f(e1) == #[trigger] f(e2)
            implies e1 == e2 by {
            lemma_entry_inj(e1, m[e1], e2, m[e2], t);
        }
    }
    vstd::set_lib::lemma_map_size(vs, rs, f);
    let sw = crate::protocol::Kademlia::lookup_defs::succeeded_within(c, key, d0);
    assert(rs.subset_of(sw)) by {
        assert forall|x: spec::PeerId| #[trigger] rs.contains(x) implies sw.contains(x) by {
            let e = choose|e: Distance| #[trigger] vs.contains(e) && f(e) == x;
            let j = choose|j: int| 0 <= j <= i && #[trigger] ks[j] == e;
            lemma_cands_at(m, t, e);
            lemma_entry_dist(e, m[e], t);
            if j < i { assert(dist_val(ks[j]) < dist_val(ks[i])); }
        }
    }
    vstd::set_lib::lemma_len_subset(rs, sw);
    assert forall|p: spec::PeerId| #[trigger] c.contains_key(p) && spec::dist(key, p) <= d0
        implies crate::protocol::Kademlia::lookup_defs::resolved(c[p]) by {
        lemma_cands_dom(m, p);
        let e = choose|e: Distance| #[trigger] m.contains_key(e) && rank_of_entry(m[e]) == p;
        lemma_cands_at(m, t, e);
        lemma_entry_dist(e, m[e], t);
        assert(ks.to_set().contains(e));
        let j = choose|j: int| 0 <= j < ks.len() && #[trigger] ks[j] == e;
        if j > i { assert(dist_val(ks[i]) < dist_val(ks[j])); }
        assert(resolved_state(m[ks[j]].state));
    }
    assert(sw.len() >= n);
}

/// [port, K3] `next` finished with every entry resolved: the lookup may finish (the spec's `ready`, its first case).
proof fn lemma_ready_all(m: Map<Distance, Peer>, t: KeyBytes, n: nat)
    requires
        forall|e: Distance| #[trigger] m.contains_key(e) ==> entry_ok(e, m[e], t) && resolved_state(m[e].state),
    ensures crate::protocol::Kademlia::lookup_defs::ready(cands_of(m), n, crate::ports::kad::surface::views::key_of_kb(t)),
{
    let c = cands_of(m);
    assert forall|p: spec::PeerId| #[trigger] c.contains_key(p) implies crate::protocol::Kademlia::lookup_defs::resolved(c[p]) by {
        lemma_cands_dom(m, p);
        let e = choose|e: Distance| #[trigger] m.contains_key(e) && rank_of_entry(m[e]) == p;
        lemma_cands_at(m, t, e);
    }
}

/// [port, K3] What a reply from `src` with closer peers `cl` teaches the candidates (the spec's `learn`, its
/// candidates part): `src` answered, every new peer becomes a candidate not yet contacted.
pub open spec fn learn_cands(c: Map<spec::PeerId, spec::Cand>, src: spec::PeerId, cl: Seq<spec::PeerId>)
    -> Map<spec::PeerId, spec::Cand>
{
    Map::new(c.dom().union(cl.to_set()), |x: spec::PeerId| if x == src { spec::Cand::Succeeded }
        else if c.contains_key(x) { c[x] } else { spec::Cand::NotContacted })
}

impl ClosestPeersIter {
    /// [port, K2] The counters' invariant.
    pub closed spec fn wf(&self) -> bool {
        &&& self.num_waiting == waiting_set(self.closest_peers@).len()
        &&& self.state matches State::Iterating { no_progress } ==> no_progress < self.config.parallelism.get()
        &&& bounded_dur(self.config.peer_timeout)
        // [port, K3] the entries read as candidates
        &&& forall|d: Distance| #[trigger] self.closest_peers@.contains_key(d) ==> entry_ok(d, self.closest_peers@[d], self.target)
    }

    /// [port, K3] The lookup's candidates and their states (the spec's `cands`).
    pub closed spec fn cands(&self) -> Map<spec::PeerId, spec::Cand> { cands_of(self.closest_peers@) }

    /// [port, K3] The iterator has finished.
    pub closed spec fn spec_finished(&self) -> bool { self.state == State::Finished }

    /// [port, K3] `rs` is the lookup's result: the first `num_results` answered peers, in distance order.
    pub closed spec fn result_is(&self, rs: Seq<spec::PeerId>) -> bool {
        exists|ks: Seq<Distance>| #[trigger] key_order(self.closest_peers@, ks)
            && rs == result_of(self.closest_peers@, ks, self.config.num_results.get() as nat)
    }

    /// [port, K3] The lookup's result is the spec's `closest_set`.
    pub proof fn lemma_result(&self, rs: Seq<spec::PeerId>)
        requires self.wf(), self.result_is(rs),
        ensures
            rs.no_duplicates(),
            crate::protocol::Kademlia::lookup_defs::closest_set(self.cands(), self.spec_num_results(),
                crate::ports::kad::surface::views::key_of_kb(self.spec_target()), rs.to_set()),
    {
        let ks = choose|ks: Seq<Distance>| #[trigger] key_order(self.closest_peers@, ks)
            && rs == result_of(self.closest_peers@, ks, self.config.num_results.get() as nat);
        lemma_result_closest(self.closest_peers@, self.target, ks, self.config.num_results.get() as nat);
    }

    /// [port, K3] The target's hashed bytes, and the number of results the lookup aims at.
    pub closed spec fn spec_target(&self) -> KeyBytes { self.target }
    pub closed spec fn spec_num_results(&self) -> nat { self.config.num_results.get() as nat }

    // [port, K2, T13-shell] the rest of `with_config` after its generic conversions (the shell is below,
    // outside `verus!`); the `BTreeMap::from_iter` over the mapped keys becomes the same inserts, in
    // order, so that a later duplicate replaces an earlier one, as `from_iter` keeps the last
    pub fn with_config_collected(config: ClosestPeersIterConfig, target: KeyBytes, known: Vec<Key<PeerId>>) -> (r: Self)
        requires
            bounded_dur(config.peer_timeout), // [port, K2] contract
            // [port, K3] the known keys are their peers' hashes (table keys are)
            forall|j: int| 0 <= j < known@.len() ==> (#[trigger] known@[j]).spec_bytes() == kb_of(peer_bytes(known@[j].spec_preimage())),
        ensures
            r.wf(), !r.spec_finished(), r.spec_target() == target, r.spec_num_results() == config.num_results.get(),
            // [port, K3] contract: the known peers, none contacted yet
            forall|x: spec::PeerId| #[trigger] r.cands().contains_key(x)
                <==> exists|j: int| 0 <= j < known@.len() && peer_rank((#[trigger] known@[j]).spec_preimage()) == x,
            forall|x: spec::PeerId| #[trigger] r.cands().contains_key(x) ==> r.cands()[x] == spec::Cand::NotContacted,
    {
        let mut closest_peers: BTreeMap<Distance, Peer> = BTreeMap::new();
        let mut i: usize = 0;
        while i < known.len()
            invariant
                i <= known@.len(),
                forall|d: Distance| #[trigger] closest_peers@.contains_key(d) ==> !(closest_peers@[d].state is Waiting),
                // [port, K3]
                forall|j: int| 0 <= j < known@.len() ==> (#[trigger] known@[j]).spec_bytes() == kb_of(peer_bytes(known@[j].spec_preimage())),
                forall|d: Distance| #[trigger] closest_peers@.contains_key(d) ==> entry_ok(d, closest_peers@[d], target),
                forall|x: spec::PeerId| #[trigger] cands_of(closest_peers@).contains_key(x)
                    <==> exists|j: int| 0 <= j < i && peer_rank((#[trigger] known@[j]).spec_preimage()) == x,
                forall|x: spec::PeerId| #[trigger] cands_of(closest_peers@).contains_key(x)
                    ==> cands_of(closest_peers@)[x] == spec::Cand::NotContacted,
            decreases known@.len() - i,
        {
            let key = known[i];
            let distance = key.distance(&target);
            let state = PeerState::NotContacted;
            proof { lemma_same_waiting(closest_peers@, distance, Peer { key, state }); }
            let ghost m0 = closest_peers@; // [port, K3]
            proof {
                broadcast use crate::ports::kad::kbucket::axiom_kb_dist_symmetric;
                crate::ports::kad::kbucket::axiom_asref_key_bytes(&target);
                lemma_peer_at(m0, target, key.spec_preimage(), distance);
                lemma_cands_write(m0, target, distance, Peer { key, state });
            }
            closest_peers.insert(distance, Peer { key, state });
            proof { // [port, K3]
                let x0 = peer_rank(key.spec_preimage());
                assert forall|x: spec::PeerId| #[trigger] cands_of(closest_peers@).contains_key(x)
                    <==> exists|j: int| 0 <= j < i + 1 && peer_rank((#[trigger] known@[j]).spec_preimage()) == x by {
                    if x == x0 { assert(peer_rank(known@[i as int].spec_preimage()) == x); }
                    if exists|j: int| 0 <= j < i + 1 && peer_rank((#[trigger] known@[j]).spec_preimage()) == x {
                        let j = choose|j: int| 0 <= j < i + 1 && peer_rank((#[trigger] known@[j]).spec_preimage()) == x;
                        if j < i { assert(cands_of(m0).contains_key(x)); }
                    }
                }
            }
            i += 1;
        }

        proof { assert(waiting_set(closest_peers@) =~= Set::empty()); } // [port, K2]

        // The iterator initially makes progress by iterating towards the target.
        let state = State::Iterating { no_progress: 0 };

        ClosestPeersIter {
            config,
            target,
            state,
            closest_peers,
            num_waiting: 0,
        }
    }

    /// Callback for delivering the result of a successful request to a peer.
    ///
    /// Delivering results of requests back to the iterator allows the iterator to make
    /// progress. The iterator is said to make progress either when the given
    /// `closer_peers` contain a peer closer to the target than any peer seen so far,
    /// or when the iterator did not yet accumulate `num_results` closest peers and
    /// `closer_peers` contains a new peer, regardless of its distance to the target.
    ///
    /// If the iterator is currently waiting for a result from `peer`,
    /// the iterator state is updated and `true` is returned. In that
    /// case, after calling this function, `next` should eventually be
    /// called again to obtain the new state of the iterator.
    ///
    /// If the iterator is finished, it is not currently waiting for a
    /// result from `peer`, or a result for `peer` has already been reported,
    /// calling this function has no effect and `false` is returned.
    // [port, K2, T13-shell] the body of `on_success` over the collected `closer_peers` (the generic shell
    // is below, outside `verus!`)
    #[verifier::exec_allows_no_decreases_clause] // [port, K2] the map iterator is unmeasured here
    pub fn on_success_collected(&mut self, peer: &PeerId, closer_peers: Vec<PeerId>) -> (r: bool)
        requires old(self).wf(), // [port, K2] contract
        ensures
            self.wf(),
            // [port, K3] contract: a reply from a peer waited for (or timed out) is learnt; otherwise nothing changes
            r ==> old(self).cands().contains_key(peer_rank(*peer))
                && (old(self).cands()[peer_rank(*peer)] == spec::Cand::Waiting
                    || old(self).cands()[peer_rank(*peer)] == spec::Cand::Unresponsive)
                && self.cands() == learn_cands(old(self).cands(), peer_rank(*peer),
                    closer_peers@.map_values(|p: PeerId| peer_rank(p))),
            !r ==> self.cands() == old(self).cands(),
            // [port, K3-5] and a reply from a peer waited for is learnt unless the iterator has finished
            r == (!old(self).spec_finished() && old(self).cands().contains_key(peer_rank(*peer))
                && (old(self).cands()[peer_rank(*peer)] == spec::Cand::Waiting
                    || old(self).cands()[peer_rank(*peer)] == spec::Cand::Unresponsive)),
            self.spec_finished() == old(self).spec_finished(),
            self.spec_target() == old(self).spec_target(), self.spec_num_results() == old(self).spec_num_results(),
    {
        if let State::Finished = self.state {
            return false;
        }

        let key = Key::from(*peer);
        let distance = key.distance(&self.target);
        proof { // [port, K3]
            crate::ports::kad::kbucket::axiom_asref_key_bytes(&self.target);
            lemma_peer_at(self.closest_peers@, self.target, *peer, distance);
        }

        // Mark the peer as succeeded.
        // [port, K2, T3] `match self.closest_peers.entry(distance) { Vacant => .., Occupied(mut e) => match
        // e.get().state { .. e.get_mut().state = .. } }` -> the same lookup through `get_mut`
        let ghost before = self.closest_peers@;
        match crate::ports::kad::shims::std_specs::btree_get_mut(&mut self.closest_peers, &distance) { // [port, K2, T9-call]
            None => return false,
            Some(e) => match e.state {
                PeerState::Waiting(..) => {
                    proof { lemma_unwaited(before, distance, Peer { key: e.key, state: PeerState::Succeeded }); }
                    proof { lemma_cands_write(before, self.target, distance, Peer { key: e.key, state: PeerState::Succeeded }); } // [port, K3]
                    // [port, K2] `debug_assert!` -> `abort` (requires false): the verifier must show it holds
                    if !(self.num_waiting > 0) { abort("assertion failed: self.num_waiting > 0"); }
                    self.num_waiting -= 1;
                    e.state = PeerState::Succeeded;
                }
                PeerState::Unresponsive => {
                    e.state = PeerState::Succeeded;
                    proof { lemma_same_waiting(before, distance, *e); }
                    proof { lemma_cands_write(before, self.target, distance, *e); } // [port, K3]
                }
                PeerState::NotContacted | PeerState::Failed | PeerState::Succeeded => {
                    proof { assert(self.closest_peers@ == before); }
                    return false
                }
            },
        }
        let ghost c1 = cands_of(self.closest_peers@); // [port, K3] the reply's peer answered
        let ghost cl = closer_peers@.map_values(|p: PeerId| peer_rank(p));

        let mut cur_range = distance;
        let num_results = self.config.num_results.get();
        // furthest_peer is the furthest peer in range among the closest_peers
        // [port, K2, T3] `self.closest_peers.iter().enumerate().nth(num_results - 1).map(|(_, peer)| peer)
        // .or_else(|| self.closest_peers.iter().last())` -> one pass that stops at index `num_results - 1`
        // and otherwise ends at the last entry; the same entry
        let mut furthest_peer: Option<Distance> = None;
        let mut idx: usize = 0;
        let mut entries = self.closest_peers.iter();
        while let Some((dist, _)) = entries.next()
            invariant idx < num_results,
        {
            furthest_peer = Some(*dist);
            if idx == num_results - 1 {
                break;
            }
            idx += 1;
        }
        if let Some(dist) = furthest_peer {
            cur_range = dist;
        }

        // Incorporate the reported closer peers into the iterator.
        //
        // The iterator makes progress if:
        //     1, the iterator did not yet accumulate enough closest peers.
        //   OR
        //     2, any of the new peers is closer to the target than any peer seen so far
        //        (i.e. is the first entry after being incorporated)
        let mut progress = self.closest_peers.len() < self.config.num_results.get();
        // [port, K2, T3] `for peer in closer_peers` (now a `Vec`) -> an index loop
        let mut i: usize = 0;
        while i < closer_peers.len()
            invariant
                i <= closer_peers@.len(),
                self.num_waiting == waiting_set(self.closest_peers@).len(),
                self.state == old(self).state, self.config == old(self).config,
                // [port, K3]
                self.target == old(self).target,
                forall|d: Distance| #[trigger] self.closest_peers@.contains_key(d) ==> entry_ok(d, self.closest_peers@[d], self.target),
                cl == closer_peers@.map_values(|p: PeerId| peer_rank(p)),
                forall|x: spec::PeerId| #[trigger] cands_of(self.closest_peers@).contains_key(x)
                    <==> (c1.contains_key(x) || exists|j: int| 0 <= j < i && #[trigger] cl[j] == x),
                forall|x: spec::PeerId| #[trigger] cands_of(self.closest_peers@).contains_key(x)
                    ==> cands_of(self.closest_peers@)[x] == (if c1.contains_key(x) { c1[x] } else { spec::Cand::NotContacted }),
            decreases closer_peers@.len() - i,
        {
            let peer = closer_peers[i];
            let key: Key<PeerId> = peer.into();
            let distance = self.target.distance(&key);
            let ghost pr = peer; // [port, K3]
            let peer = Peer {
                key,
                state: PeerState::NotContacted,
            };
            let ghost m0 = self.closest_peers@; // [port, K3]
            proof {
                broadcast use crate::ports::kad::kbucket::axiom_kb_dist_symmetric;
                crate::ports::kad::kbucket::axiom_asref_key(&key);
                assert(cl[i as int] == peer_rank(pr));
                lemma_peer_at(m0, self.target, pr, distance);
            }

            // [port, K2, T3] `match self.closest_peers.entry(distance) { Occupied(_) => false, Vacant(entry) =>
            // { entry.insert(peer); true } }` -> the same test and insert
            let is_first_insert = if self.closest_peers.contains_key(&distance) {
                false
            } else {
                proof { lemma_same_waiting(self.closest_peers@, distance, peer); }
                proof { lemma_cands_write(m0, self.target, distance, peer); } // [port, K3]
                self.closest_peers.insert(distance, peer);
                true
            };
            proof { // [port, K3]
                assert forall|x: spec::PeerId| #[trigger] cands_of(self.closest_peers@).contains_key(x)
                    <==> (c1.contains_key(x) || exists|j: int| 0 <= j < i + 1 && #[trigger] cl[j] == x) by {
                    if exists|j: int| 0 <= j < i + 1 && #[trigger] cl[j] == x {
                        let j = choose|j: int| 0 <= j < i + 1 && #[trigger] cl[j] == x;
                        if j < i { assert(cands_of(m0).contains_key(x)); }
                    }
                    if x == peer_rank(pr) && !cands_of(m0).contains_key(x) { assert(cl[i as int] == x); }
                }
            }

            progress = (is_first_insert && distance < cur_range) || progress;
            i += 1;
        }

        // Update the iterator state.
        self.state = match self.state {
            State::Iterating { no_progress } => {
                let no_progress = if progress { 0 } else { no_progress + 1 };
                if no_progress >= self.config.parallelism.get() {
                    State::Stalled
                } else {
                    State::Iterating { no_progress }
                }
            }
            State::Stalled => {
                if progress {
                    State::Iterating { no_progress: 0 }
                } else {
                    State::Stalled
                }
            }
            State::Finished => State::Finished,
        };

        proof { // [port, K3] the candidates are the old ones, learnt from the reply
            let lc = learn_cands(old(self).cands(), peer_rank(*peer), cl);
            assert forall|x: spec::PeerId| #[trigger] cands_of(self.closest_peers@).contains_key(x) <==> lc.contains_key(x) by {
                if cl.to_set().contains(x) {
                    let j = choose|j: int| 0 <= j < cl.len() && cl[j] == x;
                    assert(cl[j] == x);
                }
                if exists|j: int| 0 <= j < closer_peers@.len() && #[trigger] cl[j] == x {
                    let j = choose|j: int| 0 <= j < closer_peers@.len() && #[trigger] cl[j] == x;
                    assert(cl.to_set().contains(x)) by { assert(cl[j] == x); }
                }
            }
            assert(cands_of(self.closest_peers@) =~= lc);
        }
        true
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
    pub fn on_failure(&mut self, peer: &PeerId) -> (r: bool)
        requires old(self).wf(), // [port, K2] contract
        ensures
            self.wf(),
            // [port, K3] contract: a peer waited for (or timed out) fails; otherwise nothing changes
            r ==> !old(self).spec_finished(), // [port, K3-4b]
            r ==> old(self).cands().contains_key(peer_rank(*peer))
                && (old(self).cands()[peer_rank(*peer)] == spec::Cand::Waiting
                    || old(self).cands()[peer_rank(*peer)] == spec::Cand::Unresponsive)
                && self.cands() == old(self).cands().insert(peer_rank(*peer), spec::Cand::Failed),
            !r ==> self.cands() == old(self).cands(),
            // [port, K7-2] it fails a peer waited for (or timed out) unless the iterator has finished
            r == (!old(self).spec_finished() && old(self).cands().contains_key(peer_rank(*peer))
                && (old(self).cands()[peer_rank(*peer)] == spec::Cand::Waiting
                    || old(self).cands()[peer_rank(*peer)] == spec::Cand::Unresponsive)),
            self.spec_finished() == old(self).spec_finished(),
            self.spec_target() == old(self).spec_target(), self.spec_num_results() == old(self).spec_num_results(),
    {
        if let State::Finished = self.state {
            return false;
        }

        let key = Key::from(*peer);
        let distance = key.distance(&self.target);

        // [port, K2, T3] `entry` -> `get_mut`, as in `on_success`
        let ghost before = self.closest_peers@;
        proof { // [port, K3]
            crate::ports::kad::kbucket::axiom_asref_key_bytes(&self.target);
            lemma_peer_at(before, self.target, *peer, distance);
        }
        match crate::ports::kad::shims::std_specs::btree_get_mut(&mut self.closest_peers, &distance) { // [port, K2, T9-call]
            None => return false,
            Some(e) => match e.state {
                PeerState::Waiting(_) => {
                    proof { lemma_unwaited(before, distance, Peer { key: e.key, state: PeerState::Failed }); }
                    proof { lemma_cands_write(before, self.target, distance, Peer { key: e.key, state: PeerState::Failed }); } // [port, K3]
                    // [port, K2] `debug_assert!` -> `abort` (requires false)
                    if !(self.num_waiting > 0) { abort("assertion failed: self.num_waiting > 0"); }
                    self.num_waiting -= 1;
                    e.state = PeerState::Failed
                }
                PeerState::Unresponsive => {
                    e.state = PeerState::Failed;
                    proof { lemma_same_waiting(before, distance, *e); }
                    proof { lemma_cands_write(before, self.target, distance, *e); } // [port, K3]
                }
                PeerState::NotContacted | PeerState::Failed | PeerState::Succeeded => {
                    proof { assert(self.closest_peers@ == before); }
                    return false
                }
            },
        }

        true
    }

    /// Returns the list of peers for which the iterator is currently waiting
    /// for results.
    #[verifier::external] // [port, K2] returns `impl Iterator`; not called from verified code yet
    pub fn waiting(&self) -> impl Iterator<Item = &PeerId> {
        self.closest_peers
            .values()
            .filter_map(|peer| match peer.state {
                PeerState::Waiting(..) => Some(peer.key.preimage()),
                _ => None,
            })
    }

    /// Returns the number of peers for which the iterator is currently
    /// waiting for results.
    pub fn num_waiting(&self) -> usize {
        self.num_waiting
    }

    /// Returns true if the iterator is waiting for a response from the given peer.
    #[verifier::external] // [port, K2] reads `waiting`'s iterator
    pub fn is_waiting(&self, peer: &PeerId) -> bool {
        self.waiting().any(|p| peer == p)
    }

    /// Advances the state of the iterator, potentially getting a new peer to contact.
    #[verifier::exec_allows_no_decreases_clause] // [port, K2] the key iterator is unmeasured here
    #[verifier::spinoff_prover] // [perf, P-K2] a separate solver
    #[verifier::rlimit(40)]
    pub fn next(&mut self, now: Instant) -> (r: PeersIterState<'_>)
        requires old(self).wf(), crate::ports::kad::shims::web_time::clock_reading(now), // [port, K2] contract
        ensures
            self.wf(),
            // [port, K3] contract: the same candidates; each keeps its state, or a waited-for one times out, or the
            // one returned, not contacted before, is now waited for
            self.cands().dom() == old(self).cands().dom(),
            forall|x: spec::PeerId| #[trigger] self.cands().contains_key(x) ==> self.cands()[x] == old(self).cands()[x]
                || (old(self).cands()[x] == spec::Cand::Waiting && self.cands()[x] == spec::Cand::Unresponsive)
                || (r matches PeersIterState::Waiting(Some(std::borrow::Cow::Borrowed(p))) && x == peer_rank(*p)),
            r matches PeersIterState::Waiting(Some(c)) ==> (c matches std::borrow::Cow::Borrowed(p)
                && old(self).cands().contains_key(peer_rank(*p))
                && old(self).cands()[peer_rank(*p)] == spec::Cand::NotContacted
                && self.cands()[peer_rank(*p)] == spec::Cand::Waiting),
            (r is Finished) == self.spec_finished(),
            old(self).spec_finished() ==> r is Finished, // [port, K3] a finished iterator stays finished
            old(self).spec_finished() ==> self.cands() == old(self).cands(), // [port, K7-2] and changes nothing
            self.spec_target() == old(self).spec_target(),
            self.spec_num_results() == old(self).spec_num_results(),
            // [port, K3] the lookup finishes only when the spec lets it (`ready`)
            (r is Finished && !old(self).spec_finished()) ==> crate::protocol::Kademlia::lookup_defs::ready(self.cands(),
                self.spec_num_results(), crate::ports::kad::surface::views::key_of_kb(self.spec_target())),
    {
        if let State::Finished = self.state {
            return PeersIterState::Finished;
        }

        // Count the number of peers that returned a result. If there is a
        // request in progress to one of the `num_results` closest peers, the
        // counter is set to `None` as the iterator can only finish once
        // `num_results` closest peers have responded (or there are no more
        // peers to contact, see `num_waiting`).
        let mut result_counter = Some(0);

        // Check if the iterator is at capacity w.r.t. the allowed parallelism.
        let at_capacity = self.at_capacity();

        // [port, K2, T3] `for peer in self.closest_peers.values_mut()` -> a loop over the same iterator's entries
        // (`iter_mut`, through the trusted forward `btree_iter_mut`: std's iterator, its loans and their prophecy, finding
        // P-K2), in increasing key order. The one branch that returns a borrow of the value records its key and leaves
        // the loop, and the borrow is taken again below, once the walk has ended (`finish`). [perf, P-K2] The K5 cut
        // reached each entry by one descent of the tree after the previous key (`btree_next_mut`); the iterator steps in
        // constant time, as the original's. The proof follows the map through a ghost copy (`cur`) while it is lent.
        let ghost orig = self.closest_peers@; // [port, K3]
        let mut it = crate::ports::kad::shims::std_specs::btree_iter_mut(&mut self.closest_peers); // [perf, P-K2]
        let ghost keys = it.remaining(); // the keys in order: the order the walk follows
        let ghost fin = it.fin(); // the map when the walk ends
        let ghost mut cur = orig; // [perf, P-K2] the map as the walk has left it so far
        proof { // [port, K3]
            assert(key_order(orig, keys));
            assert(answered_upto(orig, keys, 0) =~= Set::<Distance>::empty()) by {
                assert(keys.take(0) =~= Seq::<Distance>::empty());
            }
        }
        let mut contacted: Option<Distance> = None;
        let ghost mut ki: int = 0; // [port, K5] the number of keys visited
        #[verifier::loop_isolation(false)] // [perf, P-K2] the loan's prophecy, from before the loop, holds throughout
        #[verifier::allow_complex_invariants]
        loop
            invariant_except_break
                contacted is None,
                self.num_waiting <= old(self).num_waiting,
                // [port, K3] no entry visited is left not contacted; while counting, every entry visited is resolved,
                // and the counter is the answered ones
                forall|j: int| 0 <= j < ki ==> !(cur[#[trigger] keys[j]].state is NotContacted),
                result_counter matches Some(c) ==> (forall|j: int| 0 <= j < ki ==> resolved_state(cur[#[trigger] keys[j]].state))
                    && answered_upto(cur, keys, ki).len() == c,
            invariant
                0 <= ki <= keys.len(),
                // [perf, P-K2] the walk: the keys still to come, the values lent so far ended as `cur` has them, the
                // others as they were
                it.orig() == orig, it.fin() == fin, it.remaining() == keys.skip(ki), fin.dom() == orig.dom(),
                forall|j: int| 0 <= j < ki ==> fin[#[trigger] keys[j]] == cur[keys[j]],
                forall|j: int| ki <= j < keys.len() ==> cur[#[trigger] keys[j]] == orig[keys[j]],
                // [port, K2] the counters' invariant (`wf`) over the map as the walk has left it
                self.num_waiting == waiting_set(cur).len(),
                forall|d: Distance| #[trigger] cur.contains_key(d) ==> entry_ok(d, cur[d], self.target),
                crate::ports::kad::shims::web_time::clock_reading(now),
                self.state != State::Finished,
                !at_capacity ==> old(self).num_waiting < usize::MAX,
                self.state == old(self).state, self.config == old(self).config,
                result_counter matches Some(c) ==> c < self.config.num_results.get(),
                contacted matches Some(k) ==> cur.contains_key(k),
                // [port, K3] the entries keep their keys; a state changes only by a timeout, or by the contact
                self.target == old(self).target,
                cur.dom() == orig.dom(),
                forall|d: Distance| #[trigger] cur.contains_key(d) ==> cur[d].key == orig[d].key
                    && (cand_of(cur[d].state) == cand_of(orig[d].state)
                        || (orig[d].state is Waiting && cur[d].state is Unresponsive)
                        || (contacted == Some(d) && orig[d].state is NotContacted && cur[d].state is Waiting)),
                contacted matches Some(k) ==> orig[k].state is NotContacted && cur[k].state is Waiting,
                key_order(orig, keys),
            ensures // [port, K3] leaving without a contact, every entry was visited and none is left not contacted
                contacted is None ==> ki == keys.len()
                    && forall|j: int| 0 <= j < keys.len() ==> !(cur[#[trigger] keys[j]].state is NotContacted),
            decreases keys.len() - ki,
        {
            let ghost before = cur;
            let ghost i0 = ki; // [port, K3]
            let (kr, peer) = match it.next() {
                Some(e) => e,
                None => break,
            };
            // [perf, P-K3] the key is read only for a contact: the original's walk (`values_mut`) reads no key, and a
            // copy at every step read the tree node's key array, a cache line per two keys (+30% on disjoint queries)
            let ghost k = *kr;
            proof {
                assert(keys.skip(i0)[0] == keys[i0]);
                assert(keys.skip(i0).drop_first() =~= keys.skip(i0 + 1));
                ki = ki + 1;
                assert(keys.to_set().contains(keys[i0]));
                assert forall|j: int| 0 <= j < i0 implies #[trigger] keys[j] != keys[i0] by {}
                assert(orig.contains_key(k) && before.contains_key(k));
                assert(*peer == before[k]);
            }
            match peer.state {
                PeerState::Waiting(timeout) => {
                    if now >= timeout {
                        // Unresponsive peers no longer count towards the limit for the
                        // bounded parallelism, though they might still be ongoing and
                        // their results can still be delivered to the iterator.
                        proof { lemma_unwaited(before, k, Peer { key: peer.key, state: PeerState::Unresponsive }); }
                        // [port, K2] `debug_assert!` -> `abort` (requires false)
                        if !(self.num_waiting > 0) { abort("assertion failed: self.num_waiting > 0"); }
                        self.num_waiting -= 1;
                        peer.state = PeerState::Unresponsive;
                        proof { cur = before.insert(k, *peer); } // [perf, P-K2]
                        proof { lemma_answered_step(before, cur, keys, i0); } // [port, K3]
                    } else if at_capacity {
                        // The iterator is still waiting for a result from a peer and is
                        // at capacity w.r.t. the maximum number of peers being waited on.
                        it.finish(); // [perf, P-K2] the walk ends here
                        proof { self.lemma_walk_ended(orig, keys, fin, cur, ki); } // [perf, P-K2]
                        proof { self.lemma_next_cands(orig, None); } // [port, K3]
                        return PeersIterState::WaitingAtCapacity;
                    } else {
                        // The iterator is still waiting for a result from a peer and the
                        // `result_counter` did not yet reach `num_results`. Therefore
                        // the iterator is not yet done, regardless of already successful
                        // queries to peers farther from the target.
                        result_counter = None;
                    }
                }

                PeerState::Succeeded => {
                    proof { lemma_answered_step(before, cur, keys, i0); } // [port, K3]
                    if let Some(ref mut cnt) = result_counter {
                        *cnt += 1;
                        // If `num_results` successful results have been delivered for the
                        // closest peers, the iterator is done.
                        if *cnt >= self.config.num_results.get() {
                            self.state = State::Finished;
                            it.finish(); // [perf, P-K2] the walk ends here
                            proof { // [port, K3]
                                self.lemma_walk_ended(orig, keys, fin, cur, ki);
                                self.lemma_next_cands(orig, None);
                                lemma_ready_counted(self.closest_peers@, self.target, keys, i0, self.config.num_results.get() as nat);
                            }
                            return PeersIterState::Finished;
                        }
                    }
                }

                PeerState::NotContacted => {
                    if !at_capacity {
                        let timeout = now + self.config.peer_timeout;
                        proof { lemma_waited(before, k, Peer { key: peer.key, state: PeerState::Waiting(timeout) }); }
                        peer.state = PeerState::Waiting(timeout);
                        proof { cur = before.insert(k, *peer); assert(cur.dom() =~= orig.dom()); } // [perf, P-K2]
                        self.num_waiting += 1;
                        // [port, K2, T3] `return PeersIterState::Waiting(Some(Cow::Borrowed(peer.key.preimage())))`
                        // -> leave with the key; the same return follows the loop
                        contacted = Some(*kr);
                        break;
                    } else {
                        it.finish(); // [perf, P-K2] the walk ends here
                        proof { self.lemma_walk_ended(orig, keys, fin, cur, ki); } // [perf, P-K2]
                        proof { self.lemma_next_cands(orig, None); } // [port, K3]
                        return PeersIterState::WaitingAtCapacity;
                    }
                }

                PeerState::Unresponsive | PeerState::Failed => {
                    // Skip over unresponsive or failed peers.
                    proof { lemma_answered_step(before, cur, keys, i0); } // [port, K3]
                }
            }
        }
        it.finish(); // [perf, P-K2] the walk ends here
        proof { self.lemma_walk_ended(orig, keys, fin, cur, ki); } // [perf, P-K2]
        if let Some(k) = contacted {
            match self.closest_peers.get(&k) {
                Some(peer) => {
                    proof { self.lemma_next_cands(orig, Some(k)); } // [port, K3]
                    return PeersIterState::Waiting(Some(Cow::Borrowed(peer.key.preimage())))
                }
                None => abort("the contacted peer is in the map"), // [port, K2] unreachable: the key was just written
            }
        }
        proof { self.lemma_next_cands(orig, None); } // [port, K3]

        if self.num_waiting > 0 {
            // The iterator is still waiting for results and not at capacity w.r.t.
            // the allowed parallelism, but there are no new peers to contact
            // at the moment.
            PeersIterState::Waiting(None)
        } else {
            // The iterator is finished because all available peers have been contacted
            // and the iterator is not waiting for any more results.
            self.state = State::Finished;
            proof { // [port, K3] every entry was visited, none is left not contacted, none is waited for
                let m = self.closest_peers@;
                vstd::set_lib::lemma_set_empty_equivalency_len(waiting_set(m));
                assert forall|e: Distance| #[trigger] m.contains_key(e) implies entry_ok(e, m[e], self.target)
                    && resolved_state(m[e].state) by {
                    assert(keys.to_set().contains(e));
                    let j = choose|j: int| 0 <= j < keys.len() && #[trigger] keys[j] == e;
                    assert(!(m[keys[j]].state is NotContacted));
                    if m[e].state is Waiting { assert(waiting_set(m).contains(e)); }
                }
                lemma_ready_all(m, self.target, self.config.num_results.get() as nat);
            }
            PeersIterState::Finished
        }
    }

    /// [perf, P-K2] When `next`'s walk has ended, the map is as the walk left it (`cur`): the values it lent ended as
    /// `cur` has them (`fin`, the loan's prophecy), the others kept their values (`finish`).
    proof fn lemma_walk_ended(&self, orig: Map<Distance, Peer>, keys: Seq<Distance>, fin: Map<Distance, Peer>,
        cur: Map<Distance, Peer>, ki: int)
        requires
            self.closest_peers@ == fin, key_order(orig, keys), 0 <= ki <= keys.len(),
            fin.dom() == orig.dom(), cur.dom() == orig.dom(),
            forall|j: int| 0 <= j < ki ==> fin[#[trigger] keys[j]] == cur[keys[j]],
            forall|j: int| ki <= j < keys.len() ==> cur[#[trigger] keys[j]] == orig[keys[j]],
            forall|i: int| 0 <= i < keys.skip(ki).len() ==> fin[#[trigger] keys.skip(ki)[i]] == orig[keys.skip(ki)[i]],
        ensures self.closest_peers@ == cur,
    {
        assert forall|d: Distance| #[trigger] fin.contains_key(d) implies fin[d] == cur[d] by {
            assert(keys.to_set().contains(d));
            let j = choose|j: int| 0 <= j < keys.len() && keys[j] == d;
            if j >= ki { assert(keys.skip(ki)[j - ki] == d); }
        }
        assert(fin =~= cur);
    }

    /// [port, K3] What `next`'s walk did to the candidates: the same peers, each in its old state, timed out, or (the
    /// one contacted) waited for.
    proof fn lemma_next_cands(&self, orig: Map<Distance, Peer>, contacted: Option<Distance>)
        requires
            self.wf(),
            forall|d: Distance| #[trigger] orig.contains_key(d) ==> entry_ok(d, orig[d], self.target),
            self.closest_peers@.dom() == orig.dom(),
            forall|d: Distance| #[trigger] self.closest_peers@.contains_key(d) ==> self.closest_peers@[d].key == orig[d].key
                && (cand_of(self.closest_peers@[d].state) == cand_of(orig[d].state)
                    || (orig[d].state is Waiting && self.closest_peers@[d].state is Unresponsive)
                    || (contacted == Some(d) && orig[d].state is NotContacted && self.closest_peers@[d].state is Waiting)),
            contacted matches Some(k) ==> self.closest_peers@.contains_key(k),
            contacted matches Some(k) ==> orig[k].state is NotContacted && self.closest_peers@[k].state is Waiting,
        ensures
            self.cands().dom() == cands_of(orig).dom(),
            forall|x: spec::PeerId| #[trigger] self.cands().contains_key(x) ==> self.cands()[x] == cands_of(orig)[x]
                || (cands_of(orig)[x] == spec::Cand::Waiting && self.cands()[x] == spec::Cand::Unresponsive)
                || (contacted matches Some(k) && x == rank_of_entry(self.closest_peers@[k])),
            contacted matches Some(k) ==> cands_of(orig).contains_key(rank_of_entry(self.closest_peers@[k]))
                && cands_of(orig)[rank_of_entry(self.closest_peers@[k])] == spec::Cand::NotContacted
                && self.cands()[rank_of_entry(self.closest_peers@[k])] == spec::Cand::Waiting,
    {
        let m = self.closest_peers@;
        let t = self.target;
        assert forall|x: spec::PeerId| #[trigger] self.cands().contains_key(x) <==> cands_of(orig).contains_key(x) by {
            if self.cands().contains_key(x) {
                lemma_cands_dom(m, x);
                let e = choose|e: Distance| #[trigger] m.contains_key(e) && rank_of_entry(m[e]) == x;
                lemma_cands_at(orig, t, e);
            }
            if cands_of(orig).contains_key(x) {
                lemma_cands_dom(orig, x);
                let e = choose|e: Distance| #[trigger] orig.contains_key(e) && rank_of_entry(orig[e]) == x;
                lemma_cands_at(m, t, e);
            }
        }
        assert(self.cands().dom() =~= cands_of(orig).dom());
        assert forall|x: spec::PeerId| #[trigger] self.cands().contains_key(x) implies self.cands()[x] == cands_of(orig)[x]
            || (cands_of(orig)[x] == spec::Cand::Waiting && self.cands()[x] == spec::Cand::Unresponsive)
            || (contacted matches Some(k) && x == rank_of_entry(self.closest_peers@[k])) by {
            lemma_cands_dom(m, x);
            let e = choose|e: Distance| #[trigger] m.contains_key(e) && rank_of_entry(m[e]) == x;
            lemma_cands_at(m, t, e);
            lemma_cands_at(orig, t, e);
        }
        if let Some(k) = contacted {
            lemma_cands_at(m, t, k);
            lemma_cands_at(orig, t, k);
            assert(rank_of_entry(m[k]) == rank_of_entry(orig[k]));
        }
    }

    /// Immediately transitions the iterator to [`PeersIterState::Finished`].
    pub fn finish(&mut self)
        requires old(self).wf(), // [port, K3] contract
        ensures
            self.wf(), self.spec_finished(), self.cands() == old(self).cands(),
            self.spec_target() == old(self).spec_target(), self.spec_num_results() == old(self).spec_num_results(),
    {
        self.state = State::Finished
    }

    /// Checks whether the iterator has finished.
    pub fn is_finished(&self) -> (r: bool)
        ensures r == self.spec_finished(), // [port, K3] contract
    {
        self.state == State::Finished
    }

    /// Consumes the iterator, returning the closest peers.
    #[verifier::external_body] // [port, K3] iterator adapters over the map's values; trusted for what it states
    pub fn into_result(self) -> (r: impl Iterator<Item = PeerId>)
        ensures // [port, K3] the first `num_results` answered peers, in distance order
            r.obeys_prophetic_iter_laws(), r.produces().all(|p: bool| p),
            self.result_is(r.remaining().map_values(|p: PeerId| peer_rank(p))),
    {
        self.closest_peers
            .into_values()
            .filter_map(|peer| {
                if let PeerState::Succeeded = peer.state {
                    Some(peer.key.into_preimage())
                } else {
                    None
                }
            })
            .take(self.config.num_results.get())
    }

    /// Checks if the iterator is at capacity w.r.t. the permitted parallelism.
    ///
    /// While the iterator is stalled, up to `num_results` parallel requests
    /// are allowed. This is a slightly more permissive variant of the
    /// requirement that the initiator "resends the FIND_NODE to all of the
    /// k closest nodes it has not already queried".
    fn at_capacity(&self) -> (r: bool)
        ensures // [port, K2] contract
            !r ==> self.state != State::Finished,
            !r ==> self.num_waiting < usize::MAX,
    {
        match self.state {
            State::Stalled => {
                self.num_waiting
                    >= usize::max(self.config.num_results.get(), self.config.parallelism.get())
            }
            State::Iterating { .. } => self.num_waiting >= self.config.parallelism.get(),
            State::Finished => true,
        }
    }
}

////////////////////////////////////////////////////////////////////////////////
// Private state

/// Internal state of the iterator.
#[derive(Debug, PartialEq, Eq, Copy, Clone, Structural)] // [port, K3, T9-derive] Structural: exec `==` visible to specs
enum State {
    /// The iterator is making progress by iterating towards `num_results` closest
    /// peers to the target with a maximum of `parallelism` peers for which the
    /// iterator is waiting for results at a time.
    ///
    /// > **Note**: When the iterator switches back to `Iterating` after being
    /// > `Stalled`, it may temporarily be waiting for more than `parallelism`
    /// > results from peers, with new peers only being considered once
    /// > the number pending results drops below `parallelism`.
    Iterating {
        /// The number of consecutive results that did not yield a peer closer
        /// to the target. When this number reaches `parallelism` and no new
        /// peer was discovered or at least `num_results` peers are known to
        /// the iterator, it is considered `Stalled`.
        no_progress: usize,
    },

    /// A iterator is stalled when it did not make progress after `parallelism`
    /// consecutive successful results (see `on_success`).
    ///
    /// While the iterator is stalled, the maximum allowed parallelism for pending
    /// results is increased to `num_results` in an attempt to finish the iterator.
    /// If the iterator can make progress again upon receiving the remaining
    /// results, it switches back to `Iterating`. Otherwise it will be finished.
    Stalled,

    /// The iterator is finished.
    ///
    /// A iterator finishes either when it has collected `num_results` results
    /// from the closest peers (not counting those that failed or are unresponsive)
    /// or because the iterator ran out of peers that have not yet delivered
    /// results (or failed).
    Finished,
}

/// Representation of a peer in the context of a iterator.
#[derive(Debug, Clone)]
struct Peer {
    key: Key<PeerId>,
    state: PeerState,
}

/// The state of a single `Peer`.
#[derive(Debug, Copy, Clone)]
enum PeerState {
    /// The peer has not yet been contacted.
    ///
    /// This is the starting state for every peer.
    NotContacted,

    /// The iterator is waiting for a result from the peer.
    Waiting(Instant),

    /// A result was not delivered for the peer within the configured timeout.
    ///
    /// The peer is not taken into account for the termination conditions
    /// of the iterator until and unless it responds.
    Unresponsive,

    /// Obtaining a result from the peer has failed.
    ///
    /// This is a final state, reached as a result of a call to `on_failure`.
    Failed,

    /// A successful result from the peer has been delivered.
    ///
    /// This is a final state, reached as a result of a call to `on_success`.
    Succeeded,
}

} // verus! [port, K2]

impl ClosestPeersIter { // [port, K2, T13-shell]
    /// Creates a new iterator with a default configuration.
    pub fn new<I>(target: KeyBytes, known_closest_peers: I) -> Self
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
    pub fn with_config<I, T>(
        config: ClosestPeersIterConfig,
        target: T,
        known_closest_peers: I,
    ) -> Self
    where
        I: IntoIterator<Item = Key<PeerId>>,
        T: Into<KeyBytes>,
    {
        let target = target.into();

        // Initialise the closest peers to start the iterator with.
        // [port, K2, T13-shell] the keys are taken here (the map to `(distance, Peer)` is pure, so it commutes
        // with `take`) and the map is built by `with_config_collected`
        let known = known_closest_peers.into_iter().take(K_VALUE.into()).collect::<Vec<_>>();

        Self::with_config_collected(config, target, known)
    }

    /// Callback for delivering the result of a successful request to a peer.
    pub fn on_success<I>(&mut self, peer: &PeerId, closer_peers: I) -> bool
    where
        I: IntoIterator<Item = PeerId>,
    {
        let closer_peers = closer_peers.into_iter().collect::<Vec<_>>();
        self.on_success_collected(peer, closer_peers)
    }
}

verus! { // [port, K3]
impl Default for ClosestPeersIterConfig {
    #[verifier::external_body] // [port, K3] reads `ALPHA_VALUE`/`K_VALUE` (constants outside `verus!`); 10 s is bounded
    fn default() -> (r: Self)
        ensures bounded_dur(r.peer_timeout), // [port, K3] contract
    {
        ClosestPeersIterConfig {
            parallelism: ALPHA_VALUE,
            num_results: K_VALUE,
            peer_timeout: Duration::from_secs(10),
        }
    }
}
} // verus! [port, K3]

#[cfg(test)]
mod tests {
    use std::iter;

    use crate::ports::kad::shims::libp2p_core::multihash::Multihash;
    use quickcheck::*;
    use crate::ports::kad::shims::rand::{RngExt, SeedableRng, rngs::StdRng};

    use super::*;
    use crate::ports::kad::SHA_256_MH;

    fn random_peers<R: RngExt>(n: usize, g: &mut R) -> Vec<PeerId> {
        (0..n)
            .map(|_| {
                PeerId::from_multihash(
                    Multihash::wrap(SHA_256_MH, &g.random::<[u8; 32]>()).unwrap(),
                )
                .unwrap()
            })
            .collect()
    }

    fn sorted<T: AsRef<KeyBytes>>(target: &T, peers: &[Key<PeerId>]) -> bool {
        peers
            .windows(2)
            .all(|w| w[0].distance(&target) < w[1].distance(&target))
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

    impl Arbitrary for ClosestPeersIter {
        fn arbitrary(g: &mut Gen) -> ClosestPeersIter {
            let known_closest_peers = (0..g.gen_range(1..60u8))
                .map(|_| Key::from(ArbitraryPeerId::arbitrary(g).0))
                .collect::<Vec<_>>();
            let target = Key::from(ArbitraryPeerId::arbitrary(g).0);
            let config = ClosestPeersIterConfig {
                parallelism: NonZeroUsize::new(g.gen_range(1..10)).unwrap(),
                num_results: NonZeroUsize::new(g.gen_range(1..25)).unwrap(),
                peer_timeout: Duration::from_secs(g.gen_range(10..30)),
            };
            ClosestPeersIter::with_config(config, target, known_closest_peers)
        }
    }

    #[derive(Clone, Debug)]
    struct Seed([u8; 32]);

    impl Arbitrary for Seed {
        fn arbitrary(g: &mut Gen) -> Seed {
            let seed = core::array::from_fn(|_| u8::arbitrary(g));
            Seed(seed)
        }
    }

    #[test]
    fn new_iter() {
        fn prop(iter: ClosestPeersIter) {
            let target = iter.target;

            let (keys, states): (Vec<_>, Vec<_>) = iter
                .closest_peers
                .values()
                .map(|e| (e.key, &e.state))
                .unzip();

            let none_contacted = states.iter().all(|s| matches!(s, PeerState::NotContacted));

            assert!(none_contacted, "Unexpected peer state in new iterator.");
            assert!(
                sorted(&target, &keys),
                "Closest peers in new iterator not sorted by distance to target."
            );
            assert_eq!(
                iter.num_waiting(),
                0,
                "Unexpected peers in progress in new iterator."
            );
            assert_eq!(
                iter.into_result().count(),
                0,
                "Unexpected closest peers in new iterator"
            );
        }

        QuickCheck::new().tests(10).quickcheck(prop as fn(_) -> _)
    }

    #[test]
    fn termination_and_parallelism() {
        fn prop(mut iter: ClosestPeersIter, seed: Seed) {
            let now = Instant::now();
            let mut rng = StdRng::from_seed(seed.0);

            let mut expected = iter
                .closest_peers
                .values()
                .map(|e| e.key)
                .collect::<Vec<_>>();
            let num_known = expected.len();
            let max_parallelism = usize::min(iter.config.parallelism.get(), num_known);

            let target = iter.target;
            let mut remaining;
            let mut num_failures = 0;

            'finished: loop {
                if expected.is_empty() {
                    break;
                }
                // Split off the next up to `parallelism` expected peers.
                else if expected.len() < max_parallelism {
                    remaining = Vec::new();
                } else {
                    remaining = expected.split_off(max_parallelism);
                }

                // Advance for maximum parallelism.
                for k in expected.iter() {
                    match iter.next(now) {
                        PeersIterState::Finished => break 'finished,
                        PeersIterState::Waiting(Some(p)) => assert_eq!(&*p, k.preimage()),
                        PeersIterState::Waiting(None) => panic!("Expected another peer."),
                        PeersIterState::WaitingAtCapacity => {
                            panic!("Unexpectedly reached capacity.")
                        }
                    }
                }
                let num_waiting = iter.num_waiting();
                assert_eq!(num_waiting, expected.len());

                // Check the bounded parallelism.
                if iter.at_capacity() {
                    assert_eq!(iter.next(now), PeersIterState::WaitingAtCapacity)
                }

                // Report results back to the iterator with a random number of "closer"
                // peers or an error, thus finishing the "in-flight requests".
                for (i, k) in expected.iter().enumerate() {
                    if rng.random_bool(0.75) {
                        let num_closer = rng.random_range(0..iter.config.num_results.get() + 1);
                        let closer_peers = random_peers(num_closer, &mut rng);
                        remaining.extend(closer_peers.iter().cloned().map(Key::from));
                        iter.on_success(k.preimage(), closer_peers);
                    } else {
                        num_failures += 1;
                        iter.on_failure(k.preimage());
                    }
                    assert_eq!(iter.num_waiting(), num_waiting - (i + 1));
                }

                // Re-sort the remaining expected peers for the next "round".
                remaining.sort_by_key(|k| target.distance(&k));

                expected = remaining
            }

            // The iterator must be finished.
            assert_eq!(iter.next(now), PeersIterState::Finished);
            assert_eq!(iter.state, State::Finished);

            // Determine if all peers have been contacted by the iterator. This _must_ be
            // the case if the iterator finished with fewer than the requested number
            // of results.
            let all_contacted = iter
                .closest_peers
                .values()
                .all(|e| !matches!(e.state, PeerState::NotContacted | PeerState::Waiting { .. }));

            let target = iter.target;
            let num_results = iter.config.num_results;
            let result = iter.into_result();
            let closest = result.map(Key::from).collect::<Vec<_>>();

            assert!(sorted(&target, &closest));

            if closest.len() < num_results.get() {
                // The iterator returned fewer results than requested. Therefore
                // either the initial number of known peers must have been
                // less than the desired number of results, or there must
                // have been failures.
                assert!(num_known < num_results.get() || num_failures > 0);
                // All peers must have been contacted.
                assert!(all_contacted, "Not all peers have been contacted.");
            } else {
                assert_eq!(num_results.get(), closest.len(), "Too  many results.");
            }
        }

        QuickCheck::new()
            .tests(10)
            .quickcheck(prop as fn(_, _) -> _)
    }

    #[test]
    fn no_duplicates() {
        fn prop(mut iter: ClosestPeersIter, closer: ArbitraryPeerId) -> bool {
            let now = Instant::now();

            let closer = vec![closer.0];

            // A first peer reports a "closer" peer.
            let peer1 = match iter.next(now) {
                PeersIterState::Waiting(Some(p)) => p.into_owned(),
                _ => panic!("No peer."),
            };
            iter.on_success(&peer1, closer.clone());
            // Duplicate result from the same peer.
            iter.on_success(&peer1, closer.clone());

            // If there is a second peer, let it also report the same "closer" peer.
            match iter.next(now) {
                PeersIterState::Waiting(Some(p)) => {
                    let peer2 = p.into_owned();
                    assert!(iter.on_success(&peer2, closer.clone()))
                }
                PeersIterState::Finished => {}
                _ => panic!("Unexpectedly iter state."),
            };

            // The "closer" peer must only be in the iterator once.
            let n = iter
                .closest_peers
                .values()
                .filter(|e| e.key.preimage() == &closer[0])
                .count();
            assert_eq!(n, 1);

            true
        }

        QuickCheck::new()
            .tests(10)
            .quickcheck(prop as fn(_, _) -> _)
    }

    #[test]
    fn timeout() {
        fn prop(mut iter: ClosestPeersIter) -> bool {
            let mut now = Instant::now();
            let peer = iter
                .closest_peers
                .values()
                .next()
                .unwrap()
                .key
                .into_preimage();

            // Poll the iterator for the first peer to be in progress.
            match iter.next(now) {
                PeersIterState::Waiting(Some(id)) => assert_eq!(&*id, &peer),
                _ => panic!(),
            }

            // Artificially advance the clock.
            now += iter.config.peer_timeout;

            // Advancing the iterator again should mark the first peer as unresponsive.
            let _ = iter.next(now);
            match &iter.closest_peers.values().next().unwrap() {
                Peer {
                    key,
                    state: PeerState::Unresponsive,
                } => {
                    assert_eq!(key.preimage(), &peer);
                }
                Peer { state, .. } => panic!("Unexpected peer state: {state:?}"),
            }

            let finished = iter.is_finished();
            iter.on_success(&peer, iter::empty());
            let closest = iter.into_result().collect::<Vec<_>>();

            if finished {
                // Delivering results when the iterator already finished must have
                // no effect.
                assert_eq!(Vec::<PeerId>::new(), closest)
            } else {
                // Unresponsive peers can still deliver results while the iterator
                // is not finished.
                assert_eq!(vec![peer], closest)
            }
            true
        }

        QuickCheck::new().tests(10).quickcheck(prop as fn(_) -> _)
    }

    #[test]
    fn without_success_try_up_to_k_peers() {
        fn prop(mut iter: ClosestPeersIter) {
            let now = Instant::now();

            for _ in 0..(usize::min(iter.closest_peers.len(), K_VALUE.get())) {
                match iter.next(now) {
                    PeersIterState::Waiting(Some(p)) => {
                        let peer = p.clone().into_owned();
                        iter.on_failure(&peer);
                    }
                    _ => panic!("Expected iterator to yield another peer to query."),
                }
            }

            assert_eq!(PeersIterState::Finished, iter.next(now));
        }

        QuickCheck::new().tests(10).quickcheck(prop as fn(_))
    }

    #[test]
    fn stalled_at_capacity() {
        fn prop(mut iter: ClosestPeersIter) {
            iter.state = State::Stalled;

            for i in 0..usize::max(iter.config.parallelism.get(), iter.config.num_results.get()) {
                iter.num_waiting = i;
                assert!(
                    !iter.at_capacity(),
                    "Iterator should not be at capacity if less than \
                     `max(parallelism, num_results)` requests are waiting.",
                )
            }

            iter.num_waiting =
                usize::max(iter.config.parallelism.get(), iter.config.num_results.get());
            assert!(
                iter.at_capacity(),
                "Iterator should be at capacity if `max(parallelism, num_results)` requests are \
                 waiting.",
            )
        }

        QuickCheck::new().tests(10).quickcheck(prop as fn(_))
    }
}
