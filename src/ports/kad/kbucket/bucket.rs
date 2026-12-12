//! Port of rust-libp2p `protocols/kad/src/kbucket/bucket.rs` (pinned: third_party/libp2p-kad.lock).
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

//! The internal API for a single `KBucket` in a `KBucketsTable`.
//!
//! > **Note**: Uniqueness of entries w.r.t. a `Key` in a `KBucket` is not
//! > checked in this module. This is an invariant that must hold across all
//! > buckets in a `KBucketsTable` and hence is enforced by the public API
//! > of the `KBucketsTable` and in particular the public `Entry` API.

use super::*;
pub(crate) use crate::ports::kad::K_VALUE;
use crate::ports::kad::kbucket::{rank_of_kb, asref_kb}; // [port, K3]
use crate::ports::kad::shims::std_specs::abort; // [port, K2]
use crate::ports::kad::shims::web_time::bounded_dur; // [port, K2]
use vstd::prelude::*; // [port, K2]

verus! { // [port, K2] the bucket's positions: `remove(0)`, `nodes[0]`, `insert(p, ..)`, `p - 1`, `p += 1`

broadcast use crate::ports::kad::surface::views::axiom_ticks_nonneg; // [port, K3]

/// A `PendingNode` is a `Node` that is pending insertion into a `KBucket`.
#[derive(Debug, Clone)]
pub(crate) struct PendingNode<TKey, TVal> {
    /// The pending node to insert.
    node: Node<TKey, TVal>,

    /// The status of the pending node.
    status: NodeStatus,

    /// The instant at which the pending node is eligible for insertion into a bucket.
    replace: Instant,
}

/// The status of a node in a bucket.
///
/// The status of a node in a bucket together with the time of the
/// last status change determines the position of the node in a
/// bucket.
#[derive(PartialEq, Eq, Debug, Copy, Clone, Structural)] // [port, K2, T9-derive] Structural: exec `==` visible to specs
pub enum NodeStatus {
    /// The node is considered connected.
    Connected,
    /// The node is considered disconnected.
    Disconnected,
}

impl<TKey, TVal> PendingNode<TKey, TVal> {
    /// [port, K3] The status and the node, for contracts.
    pub(crate) closed spec fn spec_status(&self) -> NodeStatus { self.status }
    pub(crate) closed spec fn spec_node(&self) -> Node<TKey, TVal> { self.node }

    /// [port, K3] `o` is `self` with at most the node's value changed.
    pub(crate) closed spec fn keeps_key(&self, o: &Self) -> bool {
        self.node.key == o.node.key && self.status == o.status && self.replace == o.replace
    }

    pub(crate) fn status(&self) -> (r: NodeStatus)
        ensures r == self.spec_status(), // [port, K3] contract
    {
        self.status
    }

    #[verifier::deprecated_postcondition_mut_ref_style(false)] // [port, K3] contract on the lent value
    pub(crate) fn value_mut(&mut self) -> (r: &mut TVal)
        ensures final(self).keeps_key(old(self)),
    {
        &mut self.node.value
    }

    pub(crate) fn is_ready(&self) -> bool {
        Instant::now() >= self.replace
    }

    #[cfg(test)]
    pub(crate) fn set_ready_at(&mut self, t: Instant) {
        self.replace = t;
    }

    pub(crate) fn into_node(self) -> (r: Node<TKey, TVal>)
        ensures r == self.spec_node(), // [port, K3] contract
    {
        self.node
    }
}

/// A `Node` in a bucket, representing a peer participating
/// in the Kademlia DHT together with an associated value (e.g. contact
/// information).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Node<TKey, TVal> {
    /// The key of the node, identifying the peer.
    pub key: TKey,
    /// The associated value.
    pub value: TVal,
}

/// The position of a node in a `KBucket`, i.e. a non-negative integer
/// in the range `[0, bucket_size)`.
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Structural)] // [port, K3, T9-derive] Structural: exec `==` visible to specs
pub(crate) struct Position(usize);
/// A `KBucket` is a list of up to `capacity` keys and associated values,
/// ordered from least-recently connected to most-recently connected.
#[derive(Debug, Clone)]
pub(crate) struct KBucket<TKey, TVal> {
    /// The nodes contained in the bucket.
    nodes: Vec<Node<TKey, TVal>>,
    /// The maximal number of nodes that a bucket can contain.
    capacity: usize,

    /// The position (index) in `nodes` that marks the first connected node.
    ///
    /// Since the entries in `nodes` are ordered from least-recently connected to
    /// most-recently connected, all entries above this index are also considered
    /// connected, i.e. the range `[0, first_connected_pos)` marks the sub-list of entries
    /// that are considered disconnected and the range
    /// `[first_connected_pos, capacity)` marks sub-list of entries that are
    /// considered connected.
    ///
    /// `None` indicates that there are no connected entries in the bucket, i.e.
    /// the bucket is either empty, or contains only entries for peers that are
    /// considered disconnected.
    first_connected_pos: Option<usize>,

    /// A node that is pending to be inserted into a full bucket, should the
    /// least-recently connected (and currently disconnected) node not be
    /// marked as connected within `unresponsive_timeout`.
    pending: Option<PendingNode<TKey, TVal>>,

    /// The timeout window before a new pending node is eligible for insertion,
    /// if the least-recently connected node is not updated as being connected
    /// in the meantime.
    pending_timeout: Duration,

    /// [port, K3, I] The clock reading of the last `apply_pending` (the time its segment closes at).
    gnow: crate::ports::kad::surface::views::GhostNat,
}

/// The result of inserting an entry into a bucket.
#[must_use]
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum InsertResult<TKey> {
    /// The entry has been successfully inserted.
    Inserted,
    /// The entry is pending insertion because the relevant bucket is currently full.
    /// The entry is inserted after a timeout elapsed, if the status of the
    /// least-recently connected (and currently disconnected) node in the bucket
    /// is not updated before the timeout expires.
    Pending {
        /// The key of the least-recently connected entry that is currently considered
        /// disconnected and whose corresponding peer should be checked for connectivity
        /// in order to prevent it from being evicted. If connectivity to the peer is
        /// re-established, the corresponding entry should be updated with
        /// [`NodeStatus::Connected`].
        disconnected: TKey,
    },
    /// The entry was not inserted because the relevant bucket is full.
    Full,
}

/// The result of applying a pending node to a bucket, possibly
/// replacing an existing node.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct AppliedPending<TKey, TVal> {
    /// The key of the inserted pending node.
    pub(crate) inserted: Node<TKey, TVal>,
    /// The node that has been evicted from the bucket to make room for the
    /// pending node, if any.
    pub(crate) evicted: Option<Node<TKey, TVal>>,
}

impl<TKey, TVal> KBucket<TKey, TVal> {
    /// [port, K2] The bucket's invariant: room for a node, at most `capacity` nodes, the first connected
    /// position names a node, and the pending timeout can be added to a clock reading.
    pub(crate) closed spec fn wf(&self) -> bool {
        &&& self.capacity >= 1
        &&& self.nodes@.len() <= self.capacity
        &&& self.first_connected_pos matches Some(p) ==> p < self.nodes@.len()
        &&& bounded_dur(self.pending_timeout)
        // [port, K3] the entries are distinct peers, and the pending candidate is not one of them
        &&& self.ranks().no_duplicates()
        &&& self.pending matches Some(pd) ==> !self.ranks().contains(key_rank(pd.node.key))
    }

    /// [port, K3] The spec rank of each entry, in bucket order.
    pub(crate) closed spec fn ranks(&self) -> Seq<nat> { ranks_of(self.nodes@) }

    /// [port, K3] The clock reading of the last `apply_pending` or of the insertion that set the candidate.
    pub(crate) closed spec fn spec_gnow(&self) -> nat { self.gnow.v@ }

    /// [port, K3] The pending timeout, for contracts.
    pub(crate) closed spec fn spec_pending_timeout(&self) -> Duration { self.pending_timeout }

    /// [port, K3] The node at a position, for contracts.
    pub(crate) closed spec fn node_at(&self, i: int) -> Node<TKey, TVal> { self.nodes@[i] }

    /// [port, K3] How the bucket reads as the spec's (coupling.md §2): entries by rank with their status,
    /// and the pending candidate with its status and deadline.
    pub(crate) closed spec fn view_b(&self) -> crate::protocol::Kademlia::types::Bucket {
        crate::protocol::Kademlia::types::Bucket {
            entries: entries_of(self.ranks(), self.first_connected_pos),
            pending: match self.pending {
                Some(pd) => Some(crate::protocol::Kademlia::types::PendingEntry {
                    peer: key_rank(pd.node.key),
                    connected: pd.status == NodeStatus::Connected,
                    deadline: crate::ports::kad::surface::views::time_of(pd.replace),
                }),
                None => None,
            },
        }
    }

    /// [port, K2] The number of nodes, the capacity, and the status of a position, for contracts.
    pub(crate) closed spec fn num_nodes(&self) -> nat { self.nodes@.len() }
    pub(crate) closed spec fn cap(&self) -> nat { self.capacity as nat }
    /// [port, K3] The bucket has room for another node.
    pub(crate) open spec fn has_room(&self) -> bool { self.num_nodes() < self.cap() }
    pub(crate) closed spec fn status_at(&self, pos: Position) -> NodeStatus {
        if (self.first_connected_pos matches Some(i) && pos.0 >= i) { NodeStatus::Connected } else { NodeStatus::Disconnected }
    }

    /// [port, K3] `o` is `self` with at most the nodes' values changed (what a lent `&mut TVal` can do).
    pub(crate) closed spec fn keeps_keys(&self, o: &Self) -> bool {
        &&& self.nodes@.len() == o.nodes@.len()
        &&& forall|i: int| 0 <= i < self.nodes@.len() ==> (#[trigger] self.nodes@[i]).key == o.nodes@[i].key
        &&& self.capacity == o.capacity && self.first_connected_pos == o.first_connected_pos
        &&& self.pending_timeout == o.pending_timeout && self.gnow == o.gnow
        &&& match (self.pending, o.pending) { (Some(a), Some(b)) => a.keeps_key(&b), (None, None) => true, _ => false }
    }

    /// [port, K3] Changing values changes nothing the spec sees.
    pub(crate) proof fn lemma_keeps_keys(&self, o: &Self)
        requires self.keeps_keys(o),
        ensures
            self.ranks() == o.ranks(), self.wf() == o.wf(), self.view_b() == o.view_b(),
            self.cap() == o.cap(), self.num_nodes() == o.num_nodes(), self.spec_gnow() == o.spec_gnow(),
    {
        assert(self.ranks() =~= o.ranks());
    }

    /// [port, K3] An entry's status in the spec's bucket is its position's status.
    pub(crate) proof fn lemma_status_view(&self, pos: Position)
        requires self.wf(), pos.index() < self.num_nodes(),
        ensures
            self.view_b().entries.contains_key(key_rank(self.node_at(pos.index() as int).key)),
            self.view_b().entries[key_rank(self.node_at(pos.index() as int).key)] == (self.status_at(pos) == NodeStatus::Connected),
    {
        lemma_entries_at(self.ranks(), self.first_connected_pos, pos.index() as int);
    }

    /// [port, K3] The spec's bucket has exactly the bucket's entries.
    pub(crate) proof fn lemma_view_dom(&self, r: nat)
        ensures self.view_b().entries.contains_key(r) <==> self.ranks().contains(r),
    {
    }

    /// [port, K3] The pending candidate is not an entry.
    pub(crate) proof fn lemma_pending_fresh(&self)
        requires self.wf(),
        ensures self.view_b().pending matches Some(pe) ==> !self.view_b().entries.contains_key(pe.peer),
    {
    }

    /// [port, K3] The spec's bucket has as many entries as the bucket.
    pub(crate) proof fn lemma_view_len(&self)
        requires self.wf(),
        ensures self.view_b().entries.dom().len() == self.num_nodes(),
    {
        self.ranks().unique_seq_to_set();
        assert(self.view_b().entries.dom() =~= self.ranks().to_set());
    }
}

/// [port, K3] What `apply_pending` does to the spec's bucket (`roomy`: the bucket had room): unchanged; or the
/// pending candidate, due at the reading `gnow`, is dropped (a full bucket of connected entries), replaces the
/// least-recently connected entry (which is disconnected), or, with room in the bucket, joins it.
pub(crate) open spec fn pending_applied<TKey, TVal>(ob: crate::protocol::Kademlia::types::Bucket,
    nb: crate::protocol::Kademlia::types::Bucket, gnow: nat, roomy: bool, r: Option<AppliedPending<TKey, TVal>>) -> bool
{
    ||| r is None && nb == ob
    ||| (ob.pending matches Some(pe) && pe.deadline <= gnow && {
            &&& nb.pending is None
            &&& match r {
                None => nb.entries == ob.entries,
                Some(ap) => match ap.evicted {
                    Some(v) => ob.entries.contains_key(key_rank(v.key)) && !ob.entries[key_rank(v.key)]
                        && nb.entries == ob.entries.remove(key_rank(v.key)).insert(pe.peer, pe.connected),
                    None => nb.entries == ob.entries.insert(pe.peer, pe.connected) && roomy,
                },
            }
        })
}

/// [port, K3] A key type whose `clone` keeps the key's bytes (`Key<T>` is one: `lemma_key_clone_keeps_rank`).
#[verifier::prophetic] // Verus 0.2026.12: `call_ensures` is prophetic
pub open spec fn clone_keeps_rank<TKey: Clone>() -> bool {
    forall|k: TKey, c: TKey| #[trigger] call_ensures(TKey::clone, (&k,), c) ==> key_rank(c) == key_rank(k)
}

pub proof fn lemma_key_clone_keeps_rank<T: Clone>()
    ensures clone_keeps_rank::<Key<T>>(),
{
    assert forall|k: Key<T>, c: Key<T>| #[trigger] call_ensures(Key::<T>::clone, (&k,), c) implies key_rank(c) == key_rank(k) by {
        crate::ports::kad::kbucket::axiom_asref_key(&k);
        crate::ports::kad::kbucket::axiom_asref_key(&c);
    }
}

/// [port, K3] The spec rank of a key (the peer its bytes belong to).
pub open spec fn key_rank<TKey>(k: TKey) -> nat { rank_of_kb(asref_kb(&k)) }

pub open spec fn ranks_of<TKey, TVal>(s: Seq<Node<TKey, TVal>>) -> Seq<nat> {
    s.map_values(|n: Node<TKey, TVal>| key_rank(n.key))
}

/// Position `i` is in the connected suffix that starts at `f`.
pub open spec fn conn_at(f: Option<usize>, i: int) -> bool { f matches Some(x) && i >= x }

/// The entries by rank, with their connection status.
pub open spec fn entries_of(rs: Seq<nat>, f: Option<usize>) -> Map<nat, bool> {
    Map::new(rs.to_set(), |r: nat| exists|i: int| 0 <= i < rs.len() && #[trigger] rs[i] == r && conn_at(f, i))
}

/// With distinct ranks, the status of the entry at `i` is whether `i` is connected.
proof fn lemma_entries_at(rs: Seq<nat>, f: Option<usize>, i: int)
    requires rs.no_duplicates(), 0 <= i < rs.len(),
    ensures entries_of(rs, f).contains_key(rs[i]), entries_of(rs, f)[rs[i]] == conn_at(f, i),
{
    assert(rs.to_set().contains(rs[i]));
    if entries_of(rs, f)[rs[i]] {
        let j = choose|j: int| 0 <= j < rs.len() && #[trigger] rs[j] == rs[i] && conn_at(f, j);
        assert(j == i);
    }
}

/// Two bucket orders with the same entries and statuses give the same map.
proof fn lemma_entries_ext(rs1: Seq<nat>, f1: Option<usize>, rs2: Seq<nat>, f2: Option<usize>, m: Map<nat, bool>)
    requires
        rs1.no_duplicates(), rs2.no_duplicates(),
        forall|r: nat| #[trigger] m.contains_key(r) <==> rs2.contains(r),
        forall|j: int| 0 <= j < rs2.len() ==> #[trigger] m[rs2[j]] == conn_at(f2, j),
    ensures entries_of(rs2, f2) == m,
{
    assert forall|r: nat| #[trigger] entries_of(rs2, f2).contains_key(r) <==> m.contains_key(r) by {}
    assert forall|r: nat| entries_of(rs2, f2).contains_key(r) implies #[trigger] entries_of(rs2, f2)[r] == m[r] by {
        let j = choose|j: int| 0 <= j < rs2.len() && rs2[j] == r;
        lemma_entries_at(rs2, f2, j);
    }
    assert(entries_of(rs2, f2) =~= m);
}

impl Position {
    /// [port, K2] The index a position names.
    pub(crate) closed spec fn index(self) -> nat { self.0 as nat }
}

impl<TKey, TVal> KBucket<TKey, TVal>
where
    TKey: Clone + AsRef<KeyBytes>,
    TVal: Clone,
{
    /// Creates a new `KBucket` with the given configuration.
    pub(crate) fn new(config: KBucketConfig) -> (r: Self)
        requires config.wf(), // [port, K2] contract
        ensures r.wf(), r.view_b() == crate::protocol::Kademlia::routing::empty_bucket(), r.cap() == config.spec_bucket_size(), // [port, K3]
    {
        // [port, K3, I] the value is bound so that the proof below can follow it
        let r = KBucket {
            nodes: Vec::with_capacity(config.bucket_size),
            capacity: config.bucket_size,
            first_connected_pos: None,
            pending: None,
            pending_timeout: config.pending_timeout,
            gnow: crate::ports::kad::surface::views::GhostNat { v: Ghost(0) }, // [port, K3, I]
        };
        proof { assert(r.ranks() =~= Seq::<nat>::empty()); assert(r.view_b().entries =~= Map::<nat, bool>::empty()); }
        r
    }

    /// Returns a reference to the pending node of the bucket, if there is any.
    pub(crate) fn pending(&self) -> Option<&PendingNode<TKey, TVal>> {
        self.pending.as_ref()
    }

    /// Returns a mutable reference to the pending node of the bucket, if there is any.
    #[verifier::deprecated_postcondition_mut_ref_style(false)] // [port, K3] contract on the lent node
    pub(crate) fn pending_mut(&mut self) -> (r: Option<&mut PendingNode<TKey, TVal>>)
        ensures
            r is Some <==> old(self).view_b().pending is Some,
            r matches Some(p) ==> (final(p).keeps_key(p) ==> final(self).keeps_keys(old(self))),
            r is None ==> *final(self) == *old(self),
    {
        // [port, K3, T3] `self.pending.as_mut()` -> the same as a `match`
        match &mut self.pending { Some(p) => Some(p), None => None }
    }

    /// Returns a reference to the pending node of the bucket, if there is any
    /// with a matching key.
    #[verifier::external_body] // [port, K2] compares through the generic `AsRef`; trusted as std's `filter`
    pub(crate) fn as_pending(&self, key: &TKey) -> (r: Option<&PendingNode<TKey, TVal>>)
        ensures // [port, K3] the same key bytes (KG1: ranks are injective in the bytes)
            r matches Some(p) ==> (self.view_b().pending matches Some(pe) && pe.peer == key_rank(*key)
                && pe.connected == (p.spec_status() == NodeStatus::Connected)),
            r is None ==> !(self.view_b().pending matches Some(pe) && pe.peer == key_rank(*key)),
    {
        self.pending()
            .filter(|p| p.node.key.as_ref() == key.as_ref())
    }

    /// Returns an iterator over the nodes in the bucket, together with their status.
    #[verifier::external] // [port, K2] returns `impl Iterator`; not called from verified code yet
    pub(crate) fn iter(&self) -> impl Iterator<Item = (&Node<TKey, TVal>, NodeStatus)> {
        self.nodes
            .iter()
            .enumerate()
            .map(move |(p, n)| (n, self.status(Position(p))))
    }

    /// Inserts the pending node into the bucket, if its timeout has elapsed,
    /// replacing the least-recently connected node.
    ///
    /// If a pending node has been inserted, its key is returned together with
    /// the node that was replaced. `None` indicates that the nodes in the
    /// bucket remained unchanged.
    #[verifier::spinoff_prover] // [port, K3] a separate solver: the proof is near the limit in the module's shared one
    pub(crate) fn apply_pending(&mut self) -> (r: Option<AppliedPending<TKey, TVal>>)
        requires old(self).wf(), // [port, K2] contract
        ensures
            self.wf(), self.cap() == old(self).cap(), // [port, K3]
            // [port, K3] contract: the effect on the spec's bucket
            pending_applied(old(self).view_b(), self.view_b(), self.spec_gnow(), old(self).num_nodes() < old(self).cap(), r),
    {
        let ghost rs0 = self.ranks(); // [port, K3]
        let ghost f0 = self.first_connected_pos;
        let ghost m0 = self.view_b().entries;
        if let Some(pending) = self.pending.take() {
            // [port, K3, I] the reading is bound so that ghost code can name it (same evaluation order)
            let now_r = Instant::now();
            self.gnow = crate::ports::kad::surface::views::GhostNat { v: Ghost(crate::ports::kad::surface::views::time_of(now_r)) };
            let ghost pk = key_rank(pending.node.key);
            let ghost pc = pending.status == NodeStatus::Connected;
            proof { assert(!rs0.contains(pk)); assert(!m0.contains_key(pk)); }
            if pending.replace <= now_r {
                if self.nodes.len() >= self.capacity {
                    if self.status(Position(0)) == NodeStatus::Connected {
                        // The bucket is full with connected nodes. Drop the pending node.
                        return None;
                    }
                    let ghost v = rs0[0]; // [port, K3] the victim
                    proof { lemma_entries_at(rs0, f0, 0); }
                    // [port, K2] `debug_assert!(self.first_connected_pos.is_none_or(|p| p > 0))` -> `abort`
                    // (requires false), with `is_none_or` as the same test in a `match` (T3)
                    if !(match self.first_connected_pos { None => true, Some(p) => p > 0 }) { abort("assertion failed: (*)"); } // (*)
                    // The pending node will be inserted.
                    let inserted = pending.node.clone();
                    // A connected pending node goes at the end of the list for
                    // the connected peers, removing the least-recently connected.
                    if pending.status == NodeStatus::Connected {
                        let evicted = Some(self.nodes.remove(0));
                        // [port, K2, T3] `.map_or_else(|| Some(self.nodes.len()), |p| p.checked_sub(1))` -> a `match`
                        self.first_connected_pos = match self.first_connected_pos {
                            None => Some(self.nodes.len()),
                            Some(p) => p.checked_sub(1),
                        };
                        self.nodes.push(pending.node);
                        proof { // [port, K3]
                            let rs1 = self.ranks();
                            let f1 = self.first_connected_pos;
                            assert(rs1 =~= rs0.remove(0).push(pk));
                            let m = m0.remove(v).insert(pk, true);
                            assert forall|j: int| 0 <= j < rs1.len() implies #[trigger] m[rs1[j]] == conn_at(f1, j) by {
                                if j < rs1.len() - 1 { lemma_entries_at(rs0, f0, j + 1); assert(rs0[j + 1] != v); }
                            }
                            assert forall|r: nat| #[trigger] m.contains_key(r) <==> rs1.contains(r) by {
                                if m.contains_key(r) && r != pk { assert(rs0.to_set().contains(r)); let j = choose|j: int| 0 <= j < rs0.len() && rs0[j] == r; assert(j != 0); assert(rs1[j - 1] == r); }
                                if rs1.contains(r) && r != pk { let j = choose|j: int| 0 <= j < rs1.len() && rs1[j] == r; assert(j < rs1.len() - 1); assert(rs0[j + 1] == r); assert(rs0.to_set().contains(r)); }
                                if r == pk { assert(rs1[rs1.len() - 1] == pk); }
                            }
                            assert(rs1.no_duplicates()) by {
                                assert forall|a: int, b: int| 0 <= a < rs1.len() && 0 <= b < rs1.len() && a != b implies rs1[a] != rs1[b] by {
                                    if a < rs1.len() - 1 && b < rs1.len() - 1 { assert(rs1[a] == rs0[a + 1] && rs1[b] == rs0[b + 1]); }
                                    else if a < rs1.len() - 1 { assert(rs1[a] == rs0[a + 1]); } else if b < rs1.len() - 1 { assert(rs1[b] == rs0[b + 1]); }
                                }
                            }
                            lemma_entries_ext(rs0, f0, rs1, f1, m);
                        }
                        return Some(AppliedPending { inserted, evicted });
                    }
                    // A disconnected pending node goes at the end of the list
                    // for the disconnected peers.
                    else if let Some(p) = self.first_connected_pos {
                        // [port, K2] `.expect("by (*)")` -> a `match` whose `None` arm aborts (requires false)
                        let insert_pos = match p.checked_sub(1) { Some(q) => q, None => abort("by (*)") };
                        let evicted = Some(self.nodes.remove(0));
                        self.nodes.insert(insert_pos, pending.node);
                        proof { // [port, K3]
                            let rs1 = self.ranks();
                            let f1 = self.first_connected_pos;
                            let q = insert_pos as int;
                            assert(rs1 =~= rs0.remove(0).insert(q, pk));
                            let m = m0.remove(v).insert(pk, false);
                            assert forall|j: int| 0 <= j < rs1.len() implies #[trigger] m[rs1[j]] == conn_at(f1, j) by {
                                if j < q { lemma_entries_at(rs0, f0, j + 1); assert(rs0[j + 1] != v); }
                                else if j > q { lemma_entries_at(rs0, f0, j); assert(rs0[j] != v); }
                            }
                            assert forall|r: nat| #[trigger] m.contains_key(r) <==> rs1.contains(r) by {
                                if m.contains_key(r) && r != pk { assert(rs0.to_set().contains(r)); let j = choose|j: int| 0 <= j < rs0.len() && rs0[j] == r; assert(j != 0);
                                    if j - 1 < q { assert(rs1[j - 1] == r); } else { assert(rs1[j] == r); } }
                                if rs1.contains(r) && r != pk { let j = choose|j: int| 0 <= j < rs1.len() && rs1[j] == r;
                                    if j < q { assert(rs0[j + 1] == r); } else { assert(j != q); assert(rs0[j] == r); } assert(rs0.to_set().contains(r)); }
                                if r == pk { assert(rs1[q] == pk); }
                            }
                            assert(rs1.no_duplicates()) by {
                                assert forall|a: int, b: int| 0 <= a < rs1.len() && 0 <= b < rs1.len() && a != b implies rs1[a] != rs1[b] by {
                                    let a0 = if a < q { a + 1 } else { a };
                                    let b0 = if b < q { b + 1 } else { b };
                                    if a != q && b != q { assert(rs1[a] == rs0[a0] && rs1[b] == rs0[b0]); }
                                    else if a == q { assert(rs1[b] == rs0[b0]); } else { assert(rs1[a] == rs0[a0]); }
                                }
                            }
                            lemma_entries_ext(rs0, f0, rs1, f1, m);
                        }
                        return Some(AppliedPending { inserted, evicted });
                    } else {
                        // All nodes are disconnected. Insert the new node as the most
                        // recently disconnected, removing the least-recently disconnected.
                        let evicted = Some(self.nodes.remove(0));
                        self.nodes.push(pending.node);
                        proof { // [port, K3]
                            let rs1 = self.ranks();
                            let f1 = self.first_connected_pos;
                            assert(rs1 =~= rs0.remove(0).push(pk));
                            let m = m0.remove(v).insert(pk, false);
                            assert forall|j: int| 0 <= j < rs1.len() implies #[trigger] m[rs1[j]] == conn_at(f1, j) by {
                                if j < rs1.len() - 1 { lemma_entries_at(rs0, f0, j + 1); assert(rs0[j + 1] != v); }
                            }
                            assert forall|r: nat| #[trigger] m.contains_key(r) <==> rs1.contains(r) by {
                                if m.contains_key(r) && r != pk { assert(rs0.to_set().contains(r)); let j = choose|j: int| 0 <= j < rs0.len() && rs0[j] == r; assert(j != 0); assert(rs1[j - 1] == r); }
                                if rs1.contains(r) && r != pk { let j = choose|j: int| 0 <= j < rs1.len() && rs1[j] == r; assert(j < rs1.len() - 1); assert(rs0[j + 1] == r); assert(rs0.to_set().contains(r)); }
                                if r == pk { assert(rs1[rs1.len() - 1] == pk); }
                            }
                            assert(rs1.no_duplicates()) by {
                                assert forall|a: int, b: int| 0 <= a < rs1.len() && 0 <= b < rs1.len() && a != b implies rs1[a] != rs1[b] by {
                                    if a < rs1.len() - 1 && b < rs1.len() - 1 { assert(rs1[a] == rs0[a + 1] && rs1[b] == rs0[b + 1]); }
                                    else if a < rs1.len() - 1 { assert(rs1[a] == rs0[a + 1]); } else if b < rs1.len() - 1 { assert(rs1[b] == rs0[b + 1]); }
                                }
                            }
                            lemma_entries_ext(rs0, f0, rs1, f1, m);
                        }
                        return Some(AppliedPending { inserted, evicted });
                    }
                } else {
                    // There is room in the bucket, so just insert the pending node.
                    let inserted = pending.node.clone();
                    match self.insert(pending.node, pending.status) {
                        InsertResult::Inserted => {
                            proof { assert(self.spec_gnow() == crate::ports::kad::surface::views::time_of(now_r)); } // [port, K3]
                            return Some(AppliedPending {
                                inserted,
                                evicted: None,
                            });
                        }
                        _ => abort("Bucket is not full."), // [port, K2] `unreachable!` -> `abort`
                    }
                }
            } else {
                self.pending = Some(pending);
            }
        }

        None
    }

    /// Updates the status of the pending node, if any.
    pub(crate) fn update_pending(&mut self, status: NodeStatus)
        requires old(self).wf(), // [port, K2] contract
        ensures
            self.wf(), self.cap() == old(self).cap(), // [port, K3]
            self.view_b() == (crate::protocol::Kademlia::types::Bucket { // [port, K3] contract
                pending: match old(self).view_b().pending {
                    Some(pe) => Some(crate::protocol::Kademlia::types::PendingEntry { connected: status == NodeStatus::Connected, ..pe }),
                    None => None },
                ..old(self).view_b() }),
    {
        if let Some(pending) = &mut self.pending {
            pending.status = status
        }
    }

    /// Removes the pending node from the bucket, if any.
    pub(crate) fn remove_pending(&mut self) -> (r: Option<PendingNode<TKey, TVal>>)
        requires old(self).wf(), // [port, K2] contract
        ensures
            self.wf(), self.cap() == old(self).cap(), // [port, K3]
            self.view_b() == (crate::protocol::Kademlia::types::Bucket { pending: None, ..old(self).view_b() }), // [port, K3]
            r is Some <==> old(self).view_b().pending is Some,
            r matches Some(p) ==> (old(self).view_b().pending matches Some(pe) && key_rank(p.spec_node().key) == pe.peer
                && (p.spec_status() == NodeStatus::Connected) == pe.connected),
    {
        self.pending.take()
    }

    /// Updates the status of the node referred to by the given key, if it is
    /// in the bucket.
    pub(crate) fn update(&mut self, key: &TKey, status: NodeStatus)
        requires old(self).wf(), // [port, K2] contract
        ensures
            self.wf(), self.cap() == old(self).cap(), // [port, K3]
            // [port, K3] contract: the entry takes the new status; the pending candidate is dropped when the
            // least-recently connected entry reconnects
            old(self).view_b().entries.contains_key(key_rank(*key)) ==> {
                &&& self.view_b().entries == old(self).view_b().entries.insert(key_rank(*key), status == NodeStatus::Connected)
                &&& self.view_b().pending == (if old(self).ranks()[0] == key_rank(*key) && status == NodeStatus::Connected {
                        None } else { old(self).view_b().pending })
            },
            !old(self).view_b().entries.contains_key(key_rank(*key)) ==> self.view_b() == old(self).view_b(),
    {
        let ghost m0 = self.view_b().entries; // [port, K3]
        let ghost rk = key_rank(*key);
        // Remove the node from its current position and then reinsert it
        // with the desired status, which puts it at the end of either the
        // prefix list of disconnected nodes or the suffix list of connected
        // nodes (i.e. most-recently disconnected or most-recently connected,
        // respectively).
        if let Some((node, _status, pos)) = self.remove(key) {
            // If the least-recently connected node re-establishes its
            // connected status, drop the pending node.
            if pos == Position(0) && status == NodeStatus::Connected {
                self.pending = None
            }
            // Reinsert the node with the desired status.
            proof { // [port, K3] the reinsertion's precondition: the pending candidate is another peer
                assert(m0.contains_key(rk));
            }
            match self.insert(node, status) {
                InsertResult::Inserted => {}
                _ => abort("The node is removed before being (re)inserted."), // [port, K2] `unreachable!` -> `abort`
            }
            proof { assert(self.view_b().entries =~= m0.insert(rk, status == NodeStatus::Connected)); } // [port, K3]
        }
    }

    /// Inserts a new node into the bucket with the given status.
    ///
    /// The status of the node to insert determines the result as follows:
    ///
    ///   * `NodeStatus::Connected`: If the bucket is full and either all nodes are connected or
    ///     there is already a pending node, insertion fails with `InsertResult::Full`. If the
    ///     bucket is full but at least one node is disconnected and there is no pending node, the
    ///     new node is inserted as pending, yielding `InsertResult::Pending`. Otherwise the bucket
    ///     has free slots and the new node is added to the end of the bucket as the most-recently
    ///     connected node.
    ///
    ///   * `NodeStatus::Disconnected`: If the bucket is full, insertion fails with
    ///     `InsertResult::Full`. Otherwise the bucket has free slots and the new node is inserted
    ///     at the position preceding the first connected node, i.e. as the most-recently
    ///     disconnected node. If there are no connected nodes, the new node is added as the last
    ///     element of the bucket.
    pub(crate) fn insert(
        &mut self,
        node: Node<TKey, TVal>,
        status: NodeStatus,
    ) -> (r: InsertResult<TKey>)
        requires
            old(self).wf(), // [port, K2] contract
            !old(self).view_b().entries.contains_key(key_rank(node.key)), // [port, K3] the peer is not known
            old(self).view_b().pending matches Some(pe) ==> pe.peer != key_rank(node.key),
        ensures
            self.wf(),
            old(self).num_nodes() < old(self).cap() ==> r is Inserted,
            self.cap() == old(self).cap(),
            // [port, K3] contract: the effect on the spec's bucket
            r is Inserted ==> self.view_b() == (crate::protocol::Kademlia::types::Bucket {
                entries: old(self).view_b().entries.insert(key_rank(node.key), status == NodeStatus::Connected),
                ..old(self).view_b() }),
            r is Inserted ==> old(self).num_nodes() < old(self).cap(),
            r is Full ==> self.view_b() == old(self).view_b(),
            !(r is Pending) ==> self.spec_gnow() == old(self).spec_gnow(),
            r is Pending ==> {
                &&& status == NodeStatus::Connected && old(self).num_nodes() >= old(self).cap()
                &&& old(self).view_b().pending is None
                &&& self.view_b().entries == old(self).view_b().entries
                &&& (self.view_b().pending matches Some(pe) && pe.peer == key_rank(node.key) && pe.connected
                    // the candidate's deadline: the insertion's clock reading plus the pending timeout
                    && pe.deadline == self.spec_gnow() + crate::ports::kad::shims::web_time::dur_ticks(self.spec_pending_timeout()))
            },
    {
        let ghost rs0 = self.ranks(); // [port, K3]
        let ghost f0 = self.first_connected_pos;
        let ghost rk = key_rank(node.key);
        let ghost m0 = self.view_b().entries;
        proof { assert(!rs0.contains(rk)) by { if rs0.contains(rk) { assert(rs0.to_set().contains(rk)); } } }
        match status {
            NodeStatus::Connected => {
                if self.nodes.len() >= self.capacity {
                    if self.first_connected_pos == Some(0) || self.pending.is_some() {
                        return InsertResult::Full;
                    } else {
                        // [port, K3, I] the reading is bound so that ghost code can name it (same evaluation order)
                        let now_r = Instant::now();
                        self.gnow = crate::ports::kad::surface::views::GhostNat { v: Ghost(crate::ports::kad::surface::views::time_of(now_r)) };
                        self.pending = Some(PendingNode {
                            node,
                            status: NodeStatus::Connected,
                            replace: now_r + self.pending_timeout,
                        });
                        proof { crate::ports::kad::shims::web_time::axiom_instant_add(now_r, self.pending_timeout); } // [port, K3]
                        return InsertResult::Pending {
                            disconnected: self.nodes[0].key.clone(),
                        };
                    }
                }
                let pos = self.nodes.len();
                // [port, K2, T3] `self.first_connected_pos.or(Some(pos))` -> a `match`
                self.first_connected_pos = match self.first_connected_pos { Some(p) => Some(p), None => Some(pos) };
                self.nodes.push(node);
                proof { // [port, K3]
                    let rs1 = self.ranks();
                    assert(rs1 =~= rs0.push(rk));
                    let m = m0.insert(rk, true);
                    assert forall|j: int| 0 <= j < rs1.len() implies #[trigger] m[rs1[j]] == conn_at(self.first_connected_pos, j) by {
                        if j < rs0.len() { lemma_entries_at(rs0, f0, j); }
                    }
                    assert forall|r: nat| #[trigger] m.contains_key(r) <==> rs1.contains(r) by {
                        if m.contains_key(r) && r != rk { assert(rs0.to_set().contains(r)); let j = choose|j: int| 0 <= j < rs0.len() && rs0[j] == r; assert(rs1[j] == r); }
                        if rs1.contains(r) && r != rk { let j = choose|j: int| 0 <= j < rs1.len() && rs1[j] == r; assert(rs0[j] == r); assert(rs0.to_set().contains(r)); }
                        if r == rk { assert(rs1[rs0.len() as int] == rk); }
                    }
                    lemma_entries_ext(rs0, f0, rs1, self.first_connected_pos, m);
                }
                InsertResult::Inserted
            }
            NodeStatus::Disconnected => {
                if self.nodes.len() >= self.capacity {
                    return InsertResult::Full;
                }
                if let Some(ref mut p) = self.first_connected_pos {
                    self.nodes.insert(*p, node);
                    *p += 1;
                } else {
                    self.nodes.push(node);
                }
                proof { // [port, K3]
                    let rs1 = self.ranks();
                    let f1 = self.first_connected_pos;
                    let m = m0.insert(rk, false);
                    match f0 {
                        Some(p) => {
                            assert(rs1 =~= rs0.insert(p as int, rk));
                            assert forall|j: int| 0 <= j < rs1.len() implies #[trigger] m[rs1[j]] == conn_at(f1, j) by {
                                if j < p { lemma_entries_at(rs0, f0, j); }
                                else if j > p { lemma_entries_at(rs0, f0, j - 1); }
                            }
                            assert forall|r: nat| #[trigger] m.contains_key(r) <==> rs1.contains(r) by {
                                if m.contains_key(r) && r != rk { assert(rs0.to_set().contains(r)); let j = choose|j: int| 0 <= j < rs0.len() && rs0[j] == r;
                                    if j < p { assert(rs1[j] == r); } else { assert(rs1[j + 1] == r); } }
                                if rs1.contains(r) && r != rk { let j = choose|j: int| 0 <= j < rs1.len() && rs1[j] == r;
                                    if j < p { assert(rs0[j] == r); } else { assert(rs0[j - 1] == r); } assert(rs0.to_set().contains(r)); }
                                if r == rk { assert(rs1[p as int] == rk); }
                            }
                            assert(rs1.no_duplicates()) by {
                                assert forall|a: int, b: int| 0 <= a < rs1.len() && 0 <= b < rs1.len() && a != b implies rs1[a] != rs1[b] by {
                                    if a == p { if b < p { assert(rs1[b] == rs0[b]); } else { assert(rs1[b] == rs0[b - 1]); } }
                                    else if b == p { if a < p { assert(rs1[a] == rs0[a]); } else { assert(rs1[a] == rs0[a - 1]); } }
                                }
                            }
                            lemma_entries_ext(rs0, f0, rs1, f1, m);
                        }
                        None => {
                            assert(rs1 =~= rs0.push(rk));
                            assert forall|j: int| 0 <= j < rs1.len() implies #[trigger] m[rs1[j]] == conn_at(f1, j) by {
                                if j < rs0.len() { lemma_entries_at(rs0, f0, j); }
                            }
                            assert forall|r: nat| #[trigger] m.contains_key(r) <==> rs1.contains(r) by {
                                if m.contains_key(r) && r != rk { assert(rs0.to_set().contains(r)); let j = choose|j: int| 0 <= j < rs0.len() && rs0[j] == r; assert(rs1[j] == r); }
                                if rs1.contains(r) && r != rk { let j = choose|j: int| 0 <= j < rs1.len() && rs1[j] == r; assert(rs0[j] == r); assert(rs0.to_set().contains(r)); }
                                if r == rk { assert(rs1[rs0.len() as int] == rk); }
                            }
                            lemma_entries_ext(rs0, f0, rs1, f1, m);
                        }
                    }
                }
                InsertResult::Inserted
            }
        }
    }

    /// Removes the node with the given key from the bucket, if it exists.
    pub(crate) fn remove(
        &mut self,
        key: &TKey,
    ) -> (r: Option<(Node<TKey, TVal>, NodeStatus, Position)>)
        requires old(self).wf(), // [port, K2] contract
        ensures
            self.wf(),
            self.cap() == old(self).cap(),
            r is Some ==> self.num_nodes() == old(self).num_nodes() - 1,
            r is None ==> self.num_nodes() == old(self).num_nodes(),
            // [port, K3] contract: the effect on the spec's bucket
            r is Some ==> old(self).view_b().entries.contains_key(key_rank(*key))
                && self.view_b() == (crate::protocol::Kademlia::types::Bucket {
                    entries: old(self).view_b().entries.remove(key_rank(*key)), ..old(self).view_b() })
                && ((r->0).1 == NodeStatus::Connected) == old(self).view_b().entries[key_rank(*key)]
                && ((r->0).2.index() == 0 <==> old(self).ranks()[0] == key_rank(*key))
                && key_rank((r->0).0.key) == key_rank(*key),
            r is None ==> !old(self).view_b().entries.contains_key(key_rank(*key)) && self.view_b() == old(self).view_b(),
    {
        let ghost rs0 = self.ranks(); // [port, K3]
        let ghost f0 = self.first_connected_pos;
        let ghost m0 = self.view_b().entries;
        let ghost rk = key_rank(*key);
        if let Some(pos) = self.position(key) {
            // Remove the node from its current position.
            let status = self.status(pos);
            let node = self.nodes.remove(pos.0);
            // Adjust `first_connected_pos` accordingly.
            match status {
                NodeStatus::Connected => {
                    // [port, K2, T3] `is_some_and(|p| p == pos.0)` -> the same test as a `match`
                    if (match self.first_connected_pos { Some(p) => p == pos.0, None => false })
                        && pos.0 == self.nodes.len()
                    {
                        // It was the last connected node.
                        self.first_connected_pos = None
                    }
                }
                NodeStatus::Disconnected => {
                    if let Some(ref mut p) = self.first_connected_pos {
                        *p -= 1;
                    }
                }
            }
            proof { // [port, K3]
                let i = pos.0 as int;
                let rs1 = self.ranks();
                let f1 = self.first_connected_pos;
                assert(rs1 =~= rs0.remove(i));
                lemma_entries_at(rs0, f0, i);
                assert(rs0[i] == rk);
                assert(rs0[0] == rk ==> i == 0);
                let m = m0.remove(rk);
                assert forall|j: int| 0 <= j < rs1.len() implies #[trigger] m[rs1[j]] == conn_at(f1, j) by {
                    if j < i { lemma_entries_at(rs0, f0, j); assert(rs0[j] != rk); } else { lemma_entries_at(rs0, f0, j + 1); assert(rs0[j + 1] != rk); }
                }
                assert forall|r: nat| #[trigger] m.contains_key(r) <==> rs1.contains(r) by {
                    if m.contains_key(r) { assert(rs0.to_set().contains(r)); let j = choose|j: int| 0 <= j < rs0.len() && rs0[j] == r;
                        assert(j != i); if j < i { assert(rs1[j] == r); } else { assert(rs1[j - 1] == r); } }
                    if rs1.contains(r) { let j = choose|j: int| 0 <= j < rs1.len() && rs1[j] == r;
                        if j < i { assert(rs0[j] == r); assert(j != i); } else { assert(rs0[j + 1] == r); } assert(rs0.to_set().contains(r)); }
                }
                assert(rs1.no_duplicates()) by {
                    assert forall|a: int, b: int| 0 <= a < rs1.len() && 0 <= b < rs1.len() && a != b implies rs1[a] != rs1[b] by {
                        let a0 = if a < i { a } else { a + 1 };
                        let b0 = if b < i { b } else { b + 1 };
                        assert(rs1[a] == rs0[a0] && rs1[b] == rs0[b0]);
                    }
                }
                lemma_entries_ext(rs0, f0, rs1, f1, m);
                assert(self.pending matches Some(pd) ==> !rs1.contains(key_rank(pd.node.key))) by {
                    if let Some(pd) = self.pending { if rs1.contains(key_rank(pd.node.key)) {
                        let j = choose|j: int| 0 <= j < rs1.len() && rs1[j] == key_rank(pd.node.key);
                        if j < i { assert(rs0[j] == key_rank(pd.node.key)); } else { assert(rs0[j + 1] == key_rank(pd.node.key)); } } }
                }
            }
            Some((node, status, pos))
        } else {
            proof { assert(!m0.contains_key(rk)); } // [port, K3]
            None
        }
    }

    /// Returns the status of the node at the given position.
    pub(crate) fn status(&self, pos: Position) -> (r: NodeStatus)
        ensures // [port, K2] contract
            r == self.status_at(pos),
    {
        // [port, K2, T3] `is_some_and(|i| pos.0 >= i)` -> the same test as a `match`
        if (match self.first_connected_pos { Some(i) => pos.0 >= i, None => false }) {
            NodeStatus::Connected
        } else {
            NodeStatus::Disconnected
        }
    }

    /// Gets the number of entries currently in the bucket.
    pub(crate) fn num_entries(&self) -> usize {
        self.nodes.len()
    }

    /// Gets the number of entries in the bucket that are considered connected.
    #[cfg(test)]
    pub(crate) fn num_connected(&self) -> usize {
        self.first_connected_pos.map_or(0, |i| self.nodes.len() - i)
    }

    /// Gets the number of entries in the bucket that are considered disconnected.
    #[cfg(test)]
    pub(crate) fn num_disconnected(&self) -> usize {
        self.nodes.len() - self.num_connected()
    }

    /// Gets the position of an node in the bucket.
    #[verifier::external_body] // [port, K2] compares through the generic `AsRef`; trusted as std's `position`
    pub(crate) fn position(&self, key: &TKey) -> (r: Option<Position>)
        ensures
            r matches Some(pos) ==> pos.index() < self.num_nodes()
                && key_rank(self.node_at(pos.index() as int).key) == key_rank(*key), // [port, K3] the same key bytes
            r is None ==> !self.ranks().contains(key_rank(*key)), // [port, K3] no node has them (KG1: ranks are injective in the bytes)
    {
        self.nodes
            .iter()
            .position(|p| p.key.as_ref() == key.as_ref())
            .map(Position)
    }

    /// Gets a mutable reference to the node identified by the given key.
    ///
    /// Returns `None` if the given key does not refer to a node in the
    /// bucket.
    #[verifier::external_body] // [port, K2] compares through the generic `AsRef`; trusted as std's `find`
    #[verifier::deprecated_postcondition_mut_ref_style(false)] // [port, K3] contract on the lent node
    pub(crate) fn get_mut(&mut self, key: &TKey) -> (r: Option<&mut Node<TKey, TVal>>)
        ensures // [port, K3] the node with the same key bytes (KG1: ranks are injective in the bytes)
            old(self).ranks().contains(key_rank(*key)) ==> r is Some,
            r matches Some(n) ==> key_rank(n.key) == key_rank(*key)
                && (final(n).key == n.key ==> final(self).keeps_keys(old(self))),
            r is None ==> *final(self) == *old(self),
    {
        self.nodes
            .iter_mut()
            .find(move |p| p.key.as_ref() == key.as_ref())
    }
}

} // verus! [port, K2]

impl<TKey, TVal> Default for KBucket<TKey, TVal> { // [port, K2] outside `verus!`: `K_VALUE` is a constant outside it
    fn default() -> Self {
        KBucket {
            nodes: Vec::with_capacity(K_VALUE.get()),
            capacity: K_VALUE.get(),
            first_connected_pos: None,
            pending: None,
            pending_timeout: Duration::from_secs(60),
            gnow: crate::ports::kad::surface::views::GhostNat { v: Ghost::assume_new() }, // [port, K3, I]
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::ports::kad::shims::libp2p_identity::PeerId;
    use quickcheck::*;

    use super::*;

    impl Arbitrary for KBucket<Key<PeerId>, ()> {
        fn arbitrary(g: &mut Gen) -> KBucket<Key<PeerId>, ()> {
            let timeout = Duration::from_secs(g.gen_range(1..g.size()) as u64);
            let mut config = KBucketConfig::default();
            config.set_pending_timeout(timeout);
            let mut bucket = KBucket::<Key<PeerId>, ()>::new(config);
            let num_nodes = g.gen_range(1..bucket.capacity + 1);
            for _ in 0..num_nodes {
                let key = Key::from(PeerId::random());
                let node = Node { key, value: () };
                let status = NodeStatus::arbitrary(g);
                match bucket.insert(node, status) {
                    InsertResult::Inserted => {}
                    _ => panic!(),
                }
            }
            bucket
        }
    }

    impl Arbitrary for NodeStatus {
        fn arbitrary(g: &mut Gen) -> NodeStatus {
            if bool::arbitrary(g) {
                NodeStatus::Connected
            } else {
                NodeStatus::Disconnected
            }
        }
    }

    impl Arbitrary for Position {
        fn arbitrary(g: &mut Gen) -> Position {
            Position(g.gen_range(0..K_VALUE.get()))
        }
    }

    // Fill a bucket with random nodes with the given status.
    fn fill_bucket(bucket: &mut KBucket<Key<PeerId>, ()>, status: NodeStatus) {
        let num_entries_start = bucket.num_entries();
        for i in 0..bucket.capacity - num_entries_start {
            let key = Key::from(PeerId::random());
            let node = Node { key, value: () };
            assert_eq!(InsertResult::Inserted, bucket.insert(node, status));
            assert_eq!(bucket.num_entries(), num_entries_start + i + 1);
        }
    }

    #[test]
    fn ordering() {
        fn prop(status: Vec<NodeStatus>) -> bool {
            let mut bucket = KBucket::<Key<PeerId>, ()>::default();

            // The expected lists of connected and disconnected nodes.
            let mut connected = VecDeque::new();
            let mut disconnected = VecDeque::new();

            // Fill the bucket, thereby populating the expected lists in insertion order.
            for status in status {
                let key = Key::from(PeerId::random());
                let node = Node { key, value: () };
                let full = bucket.num_entries() == bucket.capacity;
                if let InsertResult::Inserted = bucket.insert(node, status) {
                    let vec = match status {
                        NodeStatus::Connected => &mut connected,
                        NodeStatus::Disconnected => &mut disconnected,
                    };
                    if full {
                        vec.pop_front();
                    }
                    vec.push_back((status, key));
                }
            }

            // Get all nodes from the bucket, together with their status.
            let mut nodes = bucket.iter().map(|(n, s)| (s, n.key)).collect::<Vec<_>>();

            // Split the list of nodes at the first connected node.
            let first_connected_pos = nodes.iter().position(|(s, _)| *s == NodeStatus::Connected);
            assert_eq!(bucket.first_connected_pos, first_connected_pos);
            let tail = first_connected_pos.map_or(Vec::new(), |p| nodes.split_off(p));

            // All nodes before the first connected node must be disconnected and
            // in insertion order. Similarly, all remaining nodes must be connected
            // and in insertion order.
            disconnected == nodes && connected == tail
        }

        quickcheck(prop as fn(_) -> _);
    }

    #[test]
    fn full_bucket() {
        let mut bucket = KBucket::<Key<PeerId>, ()>::default();

        // Fill the bucket with disconnected nodes.
        fill_bucket(&mut bucket, NodeStatus::Disconnected);

        // Trying to insert another disconnected node fails.
        let key = Key::from(PeerId::random());
        let node = Node { key, value: () };
        match bucket.insert(node, NodeStatus::Disconnected) {
            InsertResult::Full => {}
            x => panic!("{x:?}"),
        }

        // One-by-one fill the bucket with connected nodes, replacing the disconnected ones.
        for i in 0..bucket.capacity {
            let (first, first_status) = bucket.iter().next().unwrap();
            let first_disconnected = first.clone();
            assert_eq!(first_status, NodeStatus::Disconnected);

            // Add a connected node, which is expected to be pending, scheduled to
            // replace the first (i.e. least-recently connected) node.
            let key = Key::from(PeerId::random());
            let node = Node { key, value: () };
            match bucket.insert(node.clone(), NodeStatus::Connected) {
                InsertResult::Pending { disconnected } => {
                    assert_eq!(disconnected, first_disconnected.key)
                }
                x => panic!("{x:?}"),
            }

            // Trying to insert another connected node fails.
            match bucket.insert(node.clone(), NodeStatus::Connected) {
                InsertResult::Full => {}
                x => panic!("{x:?}"),
            }

            assert!(bucket.pending().is_some());

            // Apply the pending node.
            let pending = bucket.pending_mut().expect("No pending node.");
            pending.set_ready_at(Instant::now().checked_sub(Duration::from_secs(1)).unwrap());
            let result = bucket.apply_pending();
            assert_eq!(
                result,
                Some(AppliedPending {
                    inserted: node.clone(),
                    evicted: Some(first_disconnected)
                })
            );
            assert_eq!(Some((&node, NodeStatus::Connected)), bucket.iter().last());
            assert!(bucket.pending().is_none());
            assert_eq!(Some(bucket.capacity - (i + 1)), bucket.first_connected_pos);
        }

        assert!(bucket.pending().is_none());
        assert_eq!(bucket.capacity, bucket.num_entries());

        // Trying to insert another connected node fails.
        let key = Key::from(PeerId::random());
        let node = Node { key, value: () };
        match bucket.insert(node, NodeStatus::Connected) {
            InsertResult::Full => {}
            x => panic!("{x:?}"),
        }
    }

    #[test]
    fn full_bucket_discard_pending() {
        let mut bucket = KBucket::<Key<PeerId>, ()>::default();
        fill_bucket(&mut bucket, NodeStatus::Disconnected);
        let (first, _) = bucket.iter().next().unwrap();
        let first_disconnected = first.clone();

        // Add a connected pending node.
        let key = Key::from(PeerId::random());
        let node = Node { key, value: () };
        if let InsertResult::Pending { disconnected } = bucket.insert(node, NodeStatus::Connected) {
            assert_eq!(&disconnected, &first_disconnected.key);
        } else {
            panic!()
        }
        assert!(bucket.pending().is_some());

        // Update the status of the first disconnected node to be connected.
        bucket.update(&first_disconnected.key, NodeStatus::Connected);

        // The pending node has been discarded.
        assert!(bucket.pending().is_none());
        assert!(bucket.iter().all(|(n, _)| n.key != key));

        // The initially disconnected node is now the most-recently connected.
        assert_eq!(
            Some((&first_disconnected, NodeStatus::Connected)),
            bucket.iter().last()
        );
        assert_eq!(
            bucket.position(&first_disconnected.key).map(|p| p.0),
            bucket.first_connected_pos
        );
        assert_eq!(1, bucket.num_connected());
        assert_eq!(bucket.capacity - 1, bucket.num_disconnected());
    }

    #[test]
    fn bucket_update() {
        fn prop(mut bucket: KBucket<Key<PeerId>, ()>, pos: Position, status: NodeStatus) -> bool {
            let num_nodes = bucket.num_entries();

            // Capture position and key of the random node to update.
            let pos = pos.0 % num_nodes;
            let key = bucket.nodes[pos].key;

            // Record the (ordered) list of status of all nodes in the bucket.
            let mut expected = bucket.iter().map(|(n, s)| (n.key, s)).collect::<Vec<_>>();

            // Update the node in the bucket.
            bucket.update(&key, status);

            // Check that the bucket now contains the node with the new status,
            // preserving the status and relative order of all other nodes.
            let expected_pos = match status {
                NodeStatus::Connected => num_nodes - 1,
                NodeStatus::Disconnected => bucket.first_connected_pos.unwrap_or(num_nodes) - 1,
            };
            expected.remove(pos);
            expected.insert(expected_pos, (key, status));
            let actual = bucket.iter().map(|(n, s)| (n.key, s)).collect::<Vec<_>>();
            expected == actual
        }

        quickcheck(prop as fn(_, _, _) -> _);
    }

    #[test]
    fn test_custom_bucket_size() {
        let bucket_sizes: [NonZeroUsize; 4] = [
            NonZeroUsize::new(2).unwrap(),
            NonZeroUsize::new(20).unwrap(),
            NonZeroUsize::new(200).unwrap(),
            NonZeroUsize::new(2000).unwrap(),
        ];
        for &size in &bucket_sizes {
            let mut config = KBucketConfig::default();
            config.set_bucket_size(size);
            let mut bucket = KBucket::<Key<PeerId>, ()>::new(config);
            fill_bucket(&mut bucket, NodeStatus::Disconnected);
            assert_eq!(size.get(), bucket.num_entries());
        }
    }
}
