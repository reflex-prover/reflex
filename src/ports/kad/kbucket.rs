//! Port of rust-libp2p `protocols/kad/src/kbucket.rs` (pinned: third_party/libp2p-kad.lock).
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

//! Implementation of a Kademlia routing table as used by a single peer
//! participating in a Kademlia DHT.
//!
//! The entry point for the API of this module is a [`KBucketsTable`].
//!
//! ## Pending Insertions
//!
//! When the bucket associated with the `Key` of an inserted entry is full
//! but contains disconnected nodes, it accepts a [`PendingEntry`].
//! Pending entries are inserted lazily when their timeout is found to be expired
//! upon querying the `KBucketsTable`. When that happens, the `KBucketsTable` records
//! an [`AppliedPending`] result which must be consumed by calling [`take_applied_pending`]
//! regularly and / or after performing lookup operations like [`entry`] and [`closest`].
//!
//! [`entry`]: KBucketsTable::entry
//! [`closest`]: KBucketsTable::closest
//! [`AppliedPending`]: bucket::AppliedPending
//! [`take_applied_pending`]: KBucketsTable::take_applied_pending
//! [`PendingEntry`]: entry::PendingEntry

// [Implementation Notes]
//
// 1. Routing Table Layout
//
// The routing table is currently implemented as a fixed-size "array" of
// buckets, ordered by increasing distance relative to a local key
// that identifies the local peer. This is an often-used, simplified
// implementation that approximates the properties of the b-tree (or prefix tree)
// implementation described in the full paper [0], whereby buckets are split on-demand.
// This should be treated as an implementation detail, however, so that the
// implementation may change in the future without breaking the API.
//
// 2. Replacement Cache
//
// In this implementation, the "replacement cache" for unresponsive peers
// consists of a single entry per bucket. Furthermore, this implementation is
// currently tailored to connection-oriented transports, meaning that the
// "LRU"-based ordering of entries in a bucket is actually based on the last reported
// connection status of the corresponding peers, from least-recently (dis)connected to
// most-recently (dis)connected, and controlled through the `Entry` API. As a result,
// the nodes in the buckets are not reordered as a result of RPC activity, but only as a
// result of nodes being marked as connected or disconnected. In particular,
// if a bucket is full and contains only entries for peers that are considered
// connected, no pending entry is accepted. See the `bucket` submodule for
// further details.
//
// [0]: https://pdos.csail.mit.edu/~petar/papers/maymounkov-kademlia-lncs.pdf

mod bucket;
mod entry;
#[allow(clippy::ptr_offset_with_cast)]
#[allow(clippy::assign_op_pattern)]
mod key;

use std::{collections::VecDeque, num::NonZeroUsize, time::Duration};

use bucket::KBucket;
pub use bucket::NodeStatus;
pub use entry::*;
pub(crate) use key::{axiom_dist_val_injective, axiom_distance_obeys_cmp, dist_val}; // [port, K2, T9-import] the distance's order axioms
pub(crate) use key::{kb_of, kb_dist, borrow_bytes, asref_kb, axiom_borrow_record_key, axiom_borrow_vec, axiom_asref_key,
    axiom_asref_key_bytes, axiom_kb_dist_symmetric, axiom_kb_dist_injective, axiom_kb_of_injective,
    rank_of_kb, axiom_rank_of_kb_injective, log2, axiom_kb_dist_zero, kb_ref, dist_bit, distance_bit, axiom_top_bit, axiom_high_bits_clear, axiom_log2_bound, honest_key, axiom_honest_key, into_kb,
    axiom_into_kb_key, app_key_bytes, into_kbucket_key_k3, into_vec_k3}; // [port, K3, T9-import] key specs
pub(crate) use bucket::{key_rank, pending_applied, lemma_key_clone_keeps_rank}; // [port, K3, T9-import]
use crate::ports::kad::shims::rand::RngExt;
use crate::ports::kad::shims::smallvec::SmallVec;
use crate::ports::kad::shims::web_time::Instant;
use vstd::prelude::*; // [port, K2]
#[allow(unused_imports)]
use vstd::std_specs::iter::IteratorSpec; // [port, K3]

/// Maximum number of k-buckets.
verus! { // [port, K2]
const NUM_BUCKETS: usize = 256;
} // verus! [port, K2]

verus! { // [port, K2]
/// The configuration for `KBucketsTable`.
#[derive(Debug, Clone, Copy)]
pub(crate) struct KBucketConfig {
    /// Maximal number of nodes that a bucket can contain.
    bucket_size: usize,
    /// Specifies the duration after creation of a [`PendingEntry`] after which
    /// it becomes eligible for insertion into a full bucket, replacing the
    /// least-recently (dis)connected node.
    pending_timeout: Duration,
}

impl KBucketConfig {
    /// [port, K2] What a bucket needs of its configuration: room for a node and a timeout that can be
    /// added to a clock reading.
    pub(crate) closed spec fn wf(&self) -> bool {
        self.bucket_size >= 1 && crate::ports::kad::shims::web_time::bounded_dur(self.pending_timeout)
    }

    /// [port, K3] The bucket capacity, for contracts.
    pub(crate) closed spec fn spec_bucket_size(&self) -> nat { self.bucket_size as nat }

    /// Modifies the maximal number of nodes that a bucket can contain.
    pub(crate) fn set_bucket_size(&mut self, bucket_size: NonZeroUsize)
        ensures old(self).wf() ==> self.wf(), // [fix, KAD-12] contract
        no_unwind // [fix, KAD-12] `Config`, whose field it changes, has a type invariant
    {
        self.bucket_size = bucket_size.get();
    }

    /// Modifies the duration after creation of a [`PendingEntry`] after which
    /// it becomes eligible for insertion into a full bucket, replacing the
    /// least-recently (dis)connected node.
    pub(crate) fn set_pending_timeout(&mut self, pending_timeout: Duration)
        requires crate::ports::kad::shims::web_time::bounded_dur(pending_timeout), // [fix, KAD-12] contract
        ensures old(self).wf() ==> self.wf(),
        no_unwind // [fix, KAD-12] `Config`, whose field it changes, has a type invariant
    {
        self.pending_timeout = pending_timeout;
    }
}
} // verus! [port, K2]

impl Default for KBucketConfig { // [port, K2] outside `verus!`: `K_VALUE` is a constant outside it
    fn default() -> Self {
        KBucketConfig {
            bucket_size: K_VALUE.get(),
            pending_timeout: Duration::from_secs(60),
        }
    }
}

verus! { // [port, K2]
/// A `KBucketsTable` represents a Kademlia routing table.
#[derive(Debug, Clone)]
pub(crate) struct KBucketsTable<TKey, TVal> {
    /// The key identifying the local peer that owns the routing table.
    local_key: TKey,
    /// The buckets comprising the routing table.
    buckets: Vec<KBucket<TKey, TVal>>,
    /// The maximal number of nodes that a bucket can contain.
    bucket_size: usize,
    /// The list of evicted entries that have been replaced with pending
    /// entries since the last call to [`KBucketsTable::take_applied_pending`].
    applied_pending: VecDeque<AppliedPending<TKey, TVal>>,
}
} // verus! [port, K2]

verus! { // [port, K3]
/// [port, K3] Every entry and the pending candidate of `bk` sit in bucket `i` of the node `me`, and none is `me`.
pub open spec fn placed(bk: crate::protocol::Kademlia::types::Bucket, me: nat, i: nat) -> bool {
    &&& forall|r: nat| #[trigger] bk.entries.contains_key(r) ==> crate::protocol::Kademlia::types::bucket_of(me, r) == i && r != me
    &&& bk.pending matches Some(pe) ==> crate::protocol::Kademlia::types::bucket_of(me, pe.peer) == i && pe.peer != me
}

/// [port, K3] Bucket `nb` is `ob`, or `ob` after `apply_pending` (what the closest-keys iterator does to a bucket).
pub(crate) open spec fn bucket_maint<TKey, TVal>(ob: KBucket<TKey, TVal>, nb: KBucket<TKey, TVal>) -> bool {
    ||| nb == ob
    ||| (nb.wf() && nb.cap() == ob.cap() && exists|r: Option<AppliedPending<TKey, TVal>>|
            #[trigger] pending_applied(ob.view_b(), nb.view_b(), nb.spec_gnow(), ob.has_room(), r))
}

/// [port, K3] `apply_pending`'s effect, read in the spec's terms.
pub(crate) proof fn lemma_applied_maint<TKey, TVal>(ob: KBucket<TKey, TVal>, nb: KBucket<TKey, TVal>, r: Option<AppliedPending<TKey, TVal>>)
    requires ob.wf(), pending_applied(ob.view_b(), nb.view_b(), nb.spec_gnow(), ob.has_room(), r),
    ensures crate::ports::kad::table_log::maint(ob.view_b(), nb.view_b(), nb.spec_gnow(), ob.cap()),
{
    ob.lemma_view_len();
    ob.lemma_pending_fresh();
    if let Some(pe) = ob.view_b().pending {
        ob.lemma_view_dom(pe.peer);
        if let Some(ap) = r {
            if let Some(v) = ap.evicted {
                let rv = key_rank(v.key);
                assert(ob.view_b().entries.contains_key(rv));
            }
        }
    }
}

pub(crate) proof fn lemma_bucket_maint<TKey, TVal>(ob: KBucket<TKey, TVal>, nb: KBucket<TKey, TVal>)
    requires ob.wf(), bucket_maint(ob, nb),
    ensures nb.wf(), nb.cap() == ob.cap(),
        crate::ports::kad::table_log::maint(ob.view_b(), nb.view_b(), nb.spec_gnow(), ob.cap()),
{
    if nb != ob {
        let r = choose|r: Option<AppliedPending<TKey, TVal>>|
            #[trigger] pending_applied(ob.view_b(), nb.view_b(), nb.spec_gnow(), ob.has_room(), r);
        lemma_applied_maint(ob, nb, r);
    }
}

/// [port, K3] Maintenance keeps every entry and candidate in its bucket.
pub proof fn lemma_maint_placed(ob: crate::protocol::Kademlia::types::Bucket, nb: crate::protocol::Kademlia::types::Bucket,
    g: nat, cap: nat, me: nat, i: nat)
    requires crate::ports::kad::table_log::maint(ob, nb, g, cap), placed(ob, me, i),
    ensures placed(nb, me, i),
{
    if nb != ob {
        let pe = ob.pending.unwrap();
        assert forall|r: nat| #[trigger] nb.entries.contains_key(r) implies
            crate::protocol::Kademlia::types::bucket_of(me, r) == i && r != me by {
            if r != pe.peer { assert(ob.entries.contains_key(r)); }
        }
    }
}

/// [port, K3] The entry a queue gained, if it gained one.
pub open spec fn applied_tail<A>(o: Seq<A>, n: Seq<A>) -> Option<A> {
    if n.len() == o.len() + 1 { Some(n.last()) } else { None }
}
} // verus! [port, K3]

verus! { // [port, K3]
/// A (type-safe) index into a `KBucketsTable`, i.e. a non-negative integer in the
/// interval `[0, NUM_BUCKETS)`.
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
struct BucketIndex(usize);

impl BucketIndex {
    /// [port, K3] A bucket index names one of the table's buckets.
    #[verifier::type_invariant]
    closed spec fn in_range(&self) -> bool { self.0 < NUM_BUCKETS }

    /// Creates a new `BucketIndex` for a `Distance`.
    ///
    /// The given distance is interpreted as the distance from a `local_key` of
    /// a `KBucketsTable`. If the distance is zero, `None` is returned, in
    /// recognition of the fact that the only key with distance `0` to a
    /// `local_key` is the `local_key` itself, which does not belong in any
    /// bucket.
    fn new(d: &Distance) -> (r: Option<BucketIndex>)
        ensures // [port, K3] contract
            dist_val(*d) == 0 ==> r is None,
            dist_val(*d) != 0 ==> (r matches Some(b) && b.0 == log2(dist_val(*d)) && b.0 < NUM_BUCKETS),
    {
        // [port, K3, T3] `d.ilog2().map(|i| BucketIndex(i as usize))` -> a `match`
        match d.ilog2() { Some(i) => Some(BucketIndex(i as usize)), None => None }
    }

    /// [port, K3] The index, for contracts.
    pub closed spec fn idx(&self) -> nat { self.0 as nat }

    /// Gets the index value as an unsigned integer.
    fn get(&self) -> (r: usize)
        ensures r == self.0, // [port, K3] contract
    {
        self.0
    }
}
} // verus! [port, K3]

impl BucketIndex {

    /// Returns the minimum inclusive and maximum inclusive [`Distance`]
    /// included in the bucket for this index.
    fn range(&self) -> (Distance, Distance) {
        let min = Distance(U256::pow(U256::from(2), U256::from(self.0)));
        if self.0 == usize::from(u8::MAX) {
            (min, Distance(U256::MAX))
        } else {
            let max = Distance(U256::pow(U256::from(2), U256::from(self.0 + 1)) - 1);
            (min, max)
        }
    }

    /// Generates a random distance that falls into the bucket for this index.
    fn rand_distance(&self, rng: &mut impl crate::ports::kad::shims::rand::Rng) -> Distance {
        let mut bytes = [0u8; 32];
        let quot = self.0 / 8;
        for i in 0..quot {
            bytes[31 - i] = rng.random();
        }
        let rem = (self.0 % 8) as u32;
        let lower = usize::pow(2, rem);
        let upper = usize::pow(2, rem + 1);
        bytes[31 - quot] = rng.random_range(lower..upper) as u8;
        Distance(U256::from_big_endian(bytes.as_slice()))
    }
}

impl<TKey, TVal> KBucketsTable<TKey, TVal>
where
    TKey: Clone + AsRef<KeyBytes>,
    TVal: Clone,
{

}

verus! { // [port, K2]
verus! { // [port, K3]
impl<TKey, TVal> KBucketsTable<TKey, TVal>
where
    TKey: Clone + AsRef<KeyBytes>,
    TVal: Clone,
{
    /// Consumes the next applied pending entry, if any.
    ///
    /// When an entry is attempted to be inserted and the respective bucket is full,
    /// it may be recorded as pending insertion after a timeout, see [`InsertResult::Pending`].
    ///
    /// If the oldest currently disconnected entry in the respective bucket does not change
    /// its status until the timeout of pending entry expires, it is evicted and
    /// the pending entry inserted instead. These insertions of pending entries
    /// happens lazily, whenever the `KBucketsTable` is accessed, and the corresponding
    /// buckets are updated accordingly. The fact that a pending entry was applied is
    /// recorded in the `KBucketsTable` in the form of `AppliedPending` results, which must be
    /// consumed by calling this function.
    pub(crate) fn take_applied_pending(&mut self) -> (r: Option<AppliedPending<TKey, TVal>>)
        ensures // [port, K3] contract: only the record of applied candidates changes
            self.table_wf() == old(self).table_wf(),
            self.spec_local_key() == old(self).spec_local_key(), self.spec_bucket_size() == old(self).spec_bucket_size(),
            self.num_buckets() == old(self).num_buckets(), self.local_rank() == old(self).local_rank(),
            forall|j: int| #[trigger] self.bucket_at(j) == old(self).bucket_at(j),
    {
        self.applied_pending.pop_front()
    }
}
} // verus! [port, K3]

impl<TKey, TVal> KBucketsTable<TKey, TVal>
where
    TKey: Clone + AsRef<KeyBytes>,
    TVal: Clone,
{
    /// Creates a new, empty Kademlia routing table with entries partitioned
    /// into buckets as per the Kademlia protocol using the provided config.
    pub(crate) fn new(local_key: TKey, config: KBucketConfig) -> (r: Self)
        requires config.wf(), // [port, K2] contract: every bucket is built from it
        ensures
            r.spec_local_key() == local_key, // [port, K3] contract
            r.local_rank() == key_rank(local_key),
            r.spec_bucket_size() == config.spec_bucket_size(),
            r.table_wf(),
            forall|i: int| 0 <= i < 256 ==> #[trigger] r.bucket_view(i) == crate::protocol::Kademlia::routing::empty_bucket(),
    {
        // [port, K2, T3] `(0..NUM_BUCKETS).map(|_| KBucket::new(config)).collect()` -> the same buckets, in a loop
        let mut buckets: Vec<KBucket<TKey, TVal>> = Vec::new();
        let mut i: usize = 0;
        while i < NUM_BUCKETS
            invariant
                i <= NUM_BUCKETS, config.wf(),
                buckets@.len() == i, // [port, K3]
                forall|j: int| 0 <= j < i ==> (#[trigger] buckets@[j]).wf()
                    && buckets@[j].view_b() == crate::protocol::Kademlia::routing::empty_bucket()
                    && buckets@[j].cap() == config.spec_bucket_size(),
            decreases NUM_BUCKETS - i,
        {
            buckets.push(KBucket::new(config));
            i += 1;
        }
        proof { // [port, K3] empty buckets are placed anywhere
            assert forall|j: int| 0 <= j < NUM_BUCKETS implies placed(#[trigger] buckets@[j].view_b(), crate::ports::kad::kbucket::bucket::key_rank(local_key), j as nat) by {
                assert(buckets@[j].view_b().entries =~= Map::<nat, bool>::empty());
            }
        }
        KBucketsTable {
            local_key,
            buckets,
            bucket_size: config.bucket_size,
            applied_pending: VecDeque::new(),
        }
    }

    /// [port, K3] The local key, for contracts.
    pub(crate) closed spec fn spec_local_key(&self) -> TKey { self.local_key }

    /// [port, K3] The local node's rank.
    pub(crate) closed spec fn local_rank(&self) -> nat { crate::ports::kad::kbucket::bucket::key_rank(self.local_key) }

    /// [port, K3] A well-formed table's buckets hold their own peers.
    pub(crate) proof fn lemma_placed(&self, i: int)
        requires self.table_wf(), 0 <= i < 256,
        ensures placed(self.bucket_view(i), self.local_rank(), i as nat),
    {
        assert(self.buckets@[i].wf() && placed(self.buckets@[i].view_b(), self.local_rank(), i as nat));
    }

    /// [port, K3] Some bucket holds the peer `r`.
    pub(crate) open spec fn holds(&self, r: nat) -> bool {
        exists|b: int| 0 <= b < 256 && #[trigger] self.bucket_view(b).entries.contains_key(r)
    }

    /// [port, K3] The number of buckets, for contracts.
    pub(crate) closed spec fn num_buckets(&self) -> nat { self.buckets@.len() }

    /// [port, K3] A table whose buckets each are the old one or the old one after `apply_pending` is well formed.
    pub(crate) proof fn lemma_table_maint(&self, t: &Self)
        requires
            self.table_wf(), t.spec_local_key() == self.spec_local_key(), t.spec_bucket_size() == self.spec_bucket_size(),
            t.num_buckets() == self.num_buckets(),
            forall|j: int| 0 <= j < 256 ==> #[trigger] bucket_maint(self.bucket_at(j), t.bucket_at(j)),
        ensures
            t.table_wf(), t.local_rank() == self.local_rank(),
            forall|j: int| 0 <= j < 256 ==> #[trigger] crate::ports::kad::table_log::maint(self.bucket_view(j), t.bucket_view(j),
                t.bucket_at(j).spec_gnow(), self.spec_bucket_size()),
    {
        assert forall|j: int| 0 <= j < 256 implies (#[trigger] t.buckets@[j]).wf()
            && placed(t.buckets@[j].view_b(), t.local_rank(), j as nat) && t.buckets@[j].cap() == t.bucket_size
            && crate::ports::kad::table_log::maint(self.bucket_view(j), t.bucket_view(j), t.bucket_at(j).spec_gnow(), self.spec_bucket_size())
        by {
            assert(bucket_maint(self.bucket_at(j), t.bucket_at(j)));
            lemma_bucket_maint(self.buckets@[j], t.buckets@[j]);
            lemma_maint_placed(self.buckets@[j].view_b(), t.buckets@[j].view_b(), t.buckets@[j].spec_gnow(),
                self.buckets@[j].cap(), self.local_rank(), j as nat);
        }
    }

    /// [port, K3] Bucket `i`, and the applied-pending queue, for contracts.
    pub(crate) closed spec fn bucket_at(&self, i: int) -> KBucket<TKey, TVal> { self.buckets@[i] }
    pub(crate) closed spec fn spec_applied(&self) -> Seq<AppliedPending<TKey, TVal>> { self.applied_pending@ }

    /// [port, K3] Bucket `i` as the spec's.
    pub(crate) open spec fn bucket_view(&self, i: int) -> crate::protocol::Kademlia::types::Bucket { self.bucket_at(i).view_b() }

    /// [port, K3] The bucket capacity, for contracts.
    pub(crate) closed spec fn spec_bucket_size(&self) -> nat { self.bucket_size as nat }

    /// [port, K3] The table's invariant: 256 well-formed buckets of the configured capacity, every entry and
    /// pending candidate in the bucket the spec's `bucket_of` gives it, and none of them the local node.
    pub(crate) closed spec fn table_wf(&self) -> bool {
        &&& self.buckets@.len() == NUM_BUCKETS
        &&& forall|i: int| 0 <= i < NUM_BUCKETS ==> (#[trigger] self.buckets@[i]).wf()
                && placed(self.buckets@[i].view_b(), self.local_rank(), i as nat)
                && self.buckets@[i].cap() == self.bucket_size
    }

    /// Returns an `Entry` for the given key, representing the state of the entry
    /// in the routing table.
    ///
    /// Returns `None` in case the key points to the local node.
    #[verifier::deprecated_postcondition_mut_ref_style(false)] // [port, K3]
    pub(crate) fn entry<'a>(&'a mut self, key: &'a TKey) -> (r: Option<Entry<'a, TKey, TVal>>)
        requires old(self).table_wf(),
        ensures // [port, K3] contract
            r is None <==> key_rank(*key) == old(self).local_rank(),
            r is None ==> *final(self) == *old(self),
            final(self).spec_local_key() == old(self).spec_local_key(),
            final(self).spec_bucket_size() == old(self).spec_bucket_size(),
            final(self).local_rank() == old(self).local_rank(),
            // the key's bucket `i` first applies its pending candidate (`mid`), then is lent to the entry; the
            // other buckets stay, and the table is well formed again once the lent bucket is
            r matches Some(en) ==> ({
                let i = crate::protocol::Kademlia::types::bucket_of(old(self).local_rank(), key_rank(*key));
                let mid = en.lent();
                &&& i < 256
                &&& mid.wf() && placed(mid.view_b(), old(self).local_rank(), i) && mid.cap() == old(self).spec_bucket_size()
                &&& crate::ports::kad::table_log::maint(old(self).bucket_view(i as int), mid.view_b(), mid.spec_gnow(),
                        old(self).spec_bucket_size())
                &&& en.place_of(mid.view_b(), *key)
                &&& final(self).spec_applied() == old(self).spec_applied()
                    || final(self).spec_applied() == old(self).spec_applied().push(final(self).spec_applied().last())
                &&& pending_applied(old(self).bucket_view(i as int), mid.view_b(), mid.spec_gnow(),
                        old(self).bucket_at(i as int).num_nodes() < old(self).bucket_at(i as int).cap(),
                        applied_tail(old(self).spec_applied(), final(self).spec_applied()))
                &&& forall|j: int| 0 <= j < 256 && j != i ==> #[trigger] final(self).bucket_at(j) == old(self).bucket_at(j)
                &&& (final(self).bucket_at(i as int).wf() && placed(final(self).bucket_view(i as int), old(self).local_rank(), i)
                        && final(self).bucket_at(i as int).cap() == old(self).spec_bucket_size()) ==> final(self).table_wf()
            }),
            match r {
                Some(Entry::Present(e, _)) => final(self).bucket_at(
                    crate::protocol::Kademlia::types::bucket_of(old(self).local_rank(), key_rank(*key)) as int) == *final(e.0.bucket),
                Some(Entry::Pending(e, _)) => final(self).bucket_at(
                    crate::protocol::Kademlia::types::bucket_of(old(self).local_rank(), key_rank(*key)) as int) == *final(e.0.bucket),
                Some(Entry::Absent(e)) => final(self).bucket_at(
                    crate::protocol::Kademlia::types::bucket_of(old(self).local_rank(), key_rank(*key)) as int) == *final(e.0.bucket),
                None => true,
            },
    {
        proof {
            broadcast use crate::ports::kad::kbucket::axiom_kb_dist_zero, crate::ports::kad::kbucket::axiom_rank_of_kb_injective;
        }
        let ghost a = asref_kb(&self.local_key);
        let ghost b = asref_kb(key);
        // [port, K3, T9-call] `self.local_key.as_ref()` -> the forwarder `kb_ref`
        let index = BucketIndex::new(&kb_ref(&self.local_key).distance(key))?;
        proof {
            crate::ports::kad::surface::views::axiom_bucket_coupling(a, b);
            assert(rank_of_kb(a) != rank_of_kb(b));
        }
        let ghost i = index.0 as int;

        let bucket = &mut self.buckets[index.get()];
        let ghost ob = *bucket; // [port, K3]
        if let Some(applied) = bucket.apply_pending() {
            proof { lemma_applied_maint(ob, *bucket, Some(applied)); } // [port, K3]
            self.applied_pending.push_back(applied)
        } else {
            proof { lemma_applied_maint(ob, *bucket, None); } // [port, K3]
        }
        Some(Entry::new(bucket, key))
    }

    /// Returns an iterator over all buckets. [port, K3] moved into `verus!` with its contract
    ///
    /// The buckets are ordered by proximity to the `local_key`, i.e. the first
    /// bucket is the closest bucket (containing at most one key).
    #[verifier::external_body] // [port, K3] an iterator adapter over the buckets; trusted as `iter_mut`
    #[verifier::deprecated_postcondition_mut_ref_style(false)] // [port, K3]
    pub(crate) fn iter(&mut self) -> impl Iterator<Item = KBucketRef<'_, TKey, TVal>> + '_
        ensures // [port, K3] each bucket the iterator reaches applies its pending candidate (`KBucketRef` lends
                // the bucket read-only), nothing else changes
            final(self).spec_local_key() == old(self).spec_local_key(),
            final(self).spec_bucket_size() == old(self).spec_bucket_size(),
            final(self).num_buckets() == old(self).num_buckets(),
            forall|j: int| 0 <= j < 256 ==> #[trigger] bucket_maint(old(self).bucket_at(j), final(self).bucket_at(j)),
    {
        let applied_pending = &mut self.applied_pending;
        self.buckets.iter_mut().enumerate().map(move |(i, b)| {
            if let Some(applied) = b.apply_pending() {
                applied_pending.push_back(applied)
            }
            KBucketRef {
                index: BucketIndex(i),
                bucket: b,
            }
        })
    }

    /// Returns the bucket for the distance to the given key. [port, K3] moved into `verus!` with its contract
    ///
    /// Returns `None` if the given key refers to the local key.
    #[verifier::external_body] // [port, K3] as `entry` up to the lent bucket (`KBucketRef` has no mutator)
    #[verifier::deprecated_postcondition_mut_ref_style(false)] // [port, K3]
    pub(crate) fn bucket<K>(&mut self, key: &K) -> (r: Option<KBucketRef<'_, TKey, TVal>>)
    where
        K: AsRef<KeyBytes>,
        ensures // [port, K3] the key's bucket applies its pending candidate, nothing else changes
            r is None <==> rank_of_kb(asref_kb(key)) == old(self).local_rank(),
            final(self).spec_local_key() == old(self).spec_local_key(),
            final(self).spec_bucket_size() == old(self).spec_bucket_size(),
            final(self).num_buckets() == old(self).num_buckets(),
            forall|j: int| 0 <= j < 256 ==> #[trigger] bucket_maint(old(self).bucket_at(j), final(self).bucket_at(j)),
    {
        let d = self.local_key.as_ref().distance(key);
        if let Some(index) = BucketIndex::new(&d) {
            let bucket = &mut self.buckets[index.0];
            if let Some(applied) = bucket.apply_pending() {
                self.applied_pending.push_back(applied)
            }
            Some(KBucketRef { bucket, index })
        } else {
            None
        }
    }

    /// Returns the local key.
    pub(crate) fn local_key(&self) -> (r: &TKey)
        ensures *r == self.spec_local_key(), // [port, K3] contract
    {
        &self.local_key
    }

    /// Returns an iterator over the keys closest to `target`, ordered by
    /// increasing distance.
    #[verifier::external_body] // [port, K2] the closest-keys iterator; signature-level
    #[verifier::deprecated_postcondition_mut_ref_style(false)] // [port, K3]
    pub(crate) fn closest_keys<'a, T>(
        &'a mut self,
        target: &'a T,
    ) -> (r: impl Iterator<Item = TKey> + 'a)
    where
        T: AsRef<KeyBytes>,
        ensures // [port, K3] each bucket the iterator reaches applies its pending candidate, nothing else changes
            final(self).spec_local_key() == old(self).spec_local_key(),
            final(self).spec_bucket_size() == old(self).spec_bucket_size(),
            final(self).num_buckets() == old(self).num_buckets(),
            forall|j: int| 0 <= j < 256 ==> #[trigger] bucket_maint(old(self).bucket_at(j), final(self).bucket_at(j)),
            // [port, K3] it yields keys of the table it leaves, each once ([fix, KAD-08] the schedule names each bucket
            // once: `ClosestBucketsIter::next`, verified), each its peer's hash (the behaviour inserts `Key::from(peer)` only)
            r.obeys_prophetic_iter_laws(),
            forall|i: int| 0 <= i < r.remaining().len() ==> honest_key(#[trigger] r.remaining()[i])
                && final(self).holds(key_rank(r.remaining()[i])),
            r.remaining().map_values(|k: TKey| key_rank(k)).no_duplicates(),
    {
        let distance = self.local_key.as_ref().distance(target);
        let bucket_size = self.bucket_size;
        ClosestIter {
            target,
            iter: None,
            table: self,
            buckets_iter: ClosestBucketsIter::new(distance),
            fmap: |(n, _status): (&Node<TKey, TVal>, NodeStatus)| n.key.clone(),
            bucket_size,
        }
    }

    /// Counts the number of nodes between the local node and the node
    /// closest to `target`.
    ///
    /// The number of nodes between the local node and the target are
    /// calculated by backtracking from the target towards the local key.
    #[verifier::external_body] // [port, K2] walks the buckets through iterators; signature-level
    pub(crate) fn count_nodes_between<T>(&mut self, target: &T) -> usize
    where
        T: AsRef<KeyBytes>,
        ensures *self == *old(self), // [port, K3] reads the buckets only (`KBucket::iter`, `num_entries`)
    {
        let local_key = self.local_key.clone();
        let distance = target.as_ref().distance(&local_key);
        let mut iter = ClosestBucketsIter::new(distance).take_while(|i| i.get() != 0);
        if let Some(i) = iter.next() {
            let num_first = self.buckets[i.get()]
                .iter()
                .filter(|(n, _)| n.key.as_ref().distance(&local_key) <= distance)
                .count();
            let num_rest: usize = iter.map(|i| self.buckets[i.get()].num_entries()).sum();
            num_first + num_rest
        } else {
            0
        }
    }
}
} // verus! [port, K2]

impl<TKey, TVal> KBucketsTable<TKey, TVal>
where
    TKey: Clone + AsRef<KeyBytes>,
    TVal: Clone,
{



    /// Returns an iterator over the nodes closest to the `target` key, ordered by
    /// increasing distance.
    pub(crate) fn closest<'a, T>(
        &'a mut self,
        target: &'a T,
    ) -> impl Iterator<Item = EntryView<TKey, TVal>> + 'a
    where
        T: Clone + AsRef<KeyBytes>,
        TVal: Clone,
    {
        let distance = self.local_key.as_ref().distance(target);
        let bucket_size = self.bucket_size;
        ClosestIter {
            target,
            iter: None,
            table: self,
            buckets_iter: ClosestBucketsIter::new(distance),
            fmap: |(n, status): (&Node<TKey, TVal>, NodeStatus)| EntryView {
                node: n.clone(),
                status,
            },
            bucket_size,
        }
    }

}

/// An iterator over (some projection of) the closest entries in a
/// `KBucketsTable` w.r.t. some target `Key`.
struct ClosestIter<'a, TTarget, TKey, TVal, TMap, TOut> {
    /// A reference to the target key whose distance to the local key determines
    /// the order in which the buckets are traversed. The resulting
    /// array from projecting the entries of each bucket using `fmap` is
    /// sorted according to the distance to the target.
    target: &'a TTarget,
    /// A reference to all buckets of the `KBucketsTable`.
    table: &'a mut KBucketsTable<TKey, TVal>,
    /// The iterator over the bucket indices in the order determined by the
    /// distance of the local key to the target.
    buckets_iter: ClosestBucketsIter,
    /// The iterator over the entries in the currently traversed bucket.
    iter: Option<ClosestIterBuffer<TOut>>,
    /// The projection function / mapping applied on each bucket as
    /// it is encountered, producing the next `iter`ator.
    fmap: TMap,
    /// The maximal number of nodes that a bucket can contain.
    bucket_size: usize,
}

verus! { // [port, K3] the bucket schedule of the closest-peers walk, with what it has yielded

/// [port, K3] The schedule's first bucket: the integer logarithm of the distance (bucket 0 at distance zero).
pub open spec fn sched_start(d: Distance) -> nat { if dist_val(d) == 0 { 0 } else { log2(dist_val(d)) } }

/// [port, K3] Zooming in from bucket `i`: the set bits of the distance below `i`, downwards.
pub open spec fn zin(d: Distance, i: nat) -> Seq<nat>
    decreases i,
{
    if i == 0 { Seq::empty() }
    else if dist_bit(d, (i - 1) as nat) { seq![(i - 1) as nat] + zin(d, (i - 1) as nat) }
    else { zin(d, (i - 1) as nat) }
}

/// [port, K3] Zooming out from bucket `i`: the clear bits of the distance above `i`, upwards, up to bucket 255.
pub open spec fn zout(d: Distance, i: nat) -> Seq<nat>
    decreases 256 - i,
{
    if i + 1 >= 256 { Seq::empty() }
    else if !dist_bit(d, i + 1) { seq![i + 1] + zout(d, i + 1) }
    else { zout(d, i + 1) }
}

/// [fix, KAD-08] Bucket 0 between the zoom-in and the zoom-out, unless the schedule has named it already: as its start
/// (`sched_start` is 0) or as the zoom-in's last bucket (bit 0 of the distance is set).
pub open spec fn mid0(d: Distance) -> Seq<nat> {
    if sched_start(d) == 0 || dist_bit(d, 0) { Seq::empty() } else { seq![0nat] }
}

/// [port, K3] The whole schedule, as `ClosestBucketsIter` yields it ([fix, KAD-08] each bucket once).
pub open spec fn sched(d: Distance) -> Seq<nat> {
    seq![sched_start(d)] + zin(d, sched_start(d)) + mid0(d) + zout(d, 0)
}

proof fn lemma_zin_step(d: Distance, i: nat)
    requires zin(d, i).len() > 0,
    ensures zin(d, i)[0] < i, dist_bit(d, zin(d, i)[0]), zin(d, zin(d, i)[0]) == zin(d, i).drop_first(),
    decreases i,
{
    if dist_bit(d, (i - 1) as nat) {
        assert((seq![(i - 1) as nat] + zin(d, (i - 1) as nat)).drop_first() =~= zin(d, (i - 1) as nat));
    } else {
        lemma_zin_step(d, (i - 1) as nat);
    }
}

proof fn lemma_zin_contains(d: Distance, i: nat, b: nat)
    ensures zin(d, i).contains(b) <==> (b < i && dist_bit(d, b)),
    decreases i,
{
    if i > 0 {
        lemma_zin_contains(d, (i - 1) as nat, b);
        if dist_bit(d, (i - 1) as nat) {
            let z = seq![(i - 1) as nat] + zin(d, (i - 1) as nat);
            if b == i - 1 { assert(z[0] == b); }
            if zin(d, (i - 1) as nat).contains(b) {
                let k = choose|k: int| 0 <= k < zin(d, (i - 1) as nat).len() && #[trigger] zin(d, (i - 1) as nat)[k] == b;
                assert(z[k + 1] == b);
            }
            if z.contains(b) && b != i - 1 {
                let k = choose|k: int| 0 <= k < z.len() && #[trigger] z[k] == b;
                assert(zin(d, (i - 1) as nat)[k - 1] == b);
            }
        }
    }
}

proof fn lemma_zout_contains(d: Distance, i: nat, b: nat)
    ensures zout(d, i).contains(b) <==> (i < b < 256 && !dist_bit(d, b)),
    decreases 256 - i,
{
    if i + 1 < 256 {
        lemma_zout_contains(d, i + 1, b);
        if !dist_bit(d, i + 1) {
            let z = seq![i + 1] + zout(d, i + 1);
            if b == i + 1 { assert(z[0] == b); }
            if zout(d, i + 1).contains(b) {
                let k = choose|k: int| 0 <= k < zout(d, i + 1).len() && #[trigger] zout(d, i + 1)[k] == b;
                assert(z[k + 1] == b);
            }
            if z.contains(b) && b != i + 1 {
                let k = choose|k: int| 0 <= k < z.len() && #[trigger] z[k] == b;
                assert(zout(d, i + 1)[k - 1] == b);
            }
        }
    }
}

/// [port, K3] The schedule reaches every bucket.
pub proof fn lemma_sched_covers(d: Distance, b: nat)
    requires b < 256,
    ensures sched(d).contains(b),
{
    let st = sched_start(d);
    let s0 = seq![st] + zin(d, st);
    let s1 = s0 + mid0(d);
    lemma_zin_contains(d, st, b);
    lemma_zout_contains(d, 0, b);
    if b == st {
        assert(sched(d)[0] == b);
    } else if b < st && dist_bit(d, b) {
        let k = choose|k: int| 0 <= k < zin(d, st).len() && #[trigger] zin(d, st)[k] == b;
        assert(sched(d)[k + 1] == b);
    } else if b == 0 {
        assert(sched(d)[s0.len() as int] == b); // [fix, KAD-08] the start and the zoom-in did not name it: `mid0` does
    } else {
        if b > st { axiom_high_bits_clear(d, b); }
        if dist_val(d) == 0 { axiom_high_bits_clear(d, b); }
        assert(!dist_bit(d, b));
        let k = choose|k: int| 0 <= k < zout(d, 0).len() && #[trigger] zout(d, 0)[k] == b;
        assert(sched(d)[s1.len() + k] == b);
    }
}

/// [port, K3] The zoom-in descends, the zoom-out ascends.
proof fn lemma_zin_desc(d: Distance, i: nat)
    ensures
        forall|a: int, b: int| 0 <= a < b < zin(d, i).len() ==> #[trigger] zin(d, i)[a] > #[trigger] zin(d, i)[b],
        forall|a: int| 0 <= a < zin(d, i).len() ==> #[trigger] zin(d, i)[a] < i && dist_bit(d, zin(d, i)[a]),
    decreases i,
{
    if i > 0 {
        let j = (i - 1) as nat;
        lemma_zin_desc(d, j);
        if dist_bit(d, j) {
            let z = seq![j] + zin(d, j);
            assert forall|a: int| 0 <= a < z.len() implies #[trigger] z[a] < i && dist_bit(d, z[a]) by {
                if a > 0 { assert(z[a] == zin(d, j)[a - 1]); }
            }
            assert forall|a: int, b: int| 0 <= a < b < z.len() implies #[trigger] z[a] > #[trigger] z[b] by {
                assert(z[b] == zin(d, j)[b - 1]);
                if a > 0 { assert(z[a] == zin(d, j)[a - 1]); }
            }
        }
    }
}

proof fn lemma_zout_asc(d: Distance, i: nat)
    ensures
        forall|a: int, b: int| 0 <= a < b < zout(d, i).len() ==> #[trigger] zout(d, i)[a] < #[trigger] zout(d, i)[b],
        forall|a: int| 0 <= a < zout(d, i).len() ==> #[trigger] zout(d, i)[a] > i && !dist_bit(d, zout(d, i)[a]),
    decreases 256 - i,
{
    if i + 1 < 256 {
        let j = i + 1;
        lemma_zout_asc(d, j);
        if !dist_bit(d, j) {
            let z = seq![j] + zout(d, j);
            assert forall|a: int| 0 <= a < z.len() implies #[trigger] z[a] > i && !dist_bit(d, z[a]) by {
                if a > 0 { assert(z[a] == zout(d, j)[a - 1]); }
            }
            assert forall|a: int, b: int| 0 <= a < b < z.len() implies #[trigger] z[a] < #[trigger] z[b] by {
                assert(z[b] == zout(d, j)[b - 1]);
                if a > 0 { assert(z[a] == zout(d, j)[a - 1]); }
            }
        }
    }
}

/// [port, K3] The schedule names buckets of the table.
pub proof fn lemma_sched_range(d: Distance)
    ensures forall|a: int| 0 <= a < sched(d).len() ==> #[trigger] sched(d)[a] < 256,
{
    let st = sched_start(d);
    let zi = zin(d, st);
    let zo = zout(d, 0);
    lemma_zin_desc(d, st);
    lemma_zout_asc(d, 0);
    axiom_log2_bound(d);
    let sc = sched(d);
    let n1 = 1 + zi.len();
    let n2 = n1 + mid0(d).len(); // [fix, KAD-08]
    assert forall|a: int| 0 <= a < sc.len() implies #[trigger] sc[a] < 256 by {
        if 1 <= a < n1 { assert(sc[a] == zi[a - 1]); }
        else if n1 <= a < n2 { assert(sc[a] == mid0(d)[a - n1]); }
        else if a >= n2 && a > 0 {
            assert(sc[a] == zo[a - n2]);
            lemma_zout_contains(d, 0, sc[a]);
            assert(zo.contains(sc[a]));
        }
    }
}

/// [fix, KAD-08] The schedule names each bucket once.
pub proof fn lemma_sched_distinct(d: Distance)
    ensures forall|a: int, b: int| 0 <= a < b < sched(d).len() ==> #[trigger] sched(d)[a] != #[trigger] sched(d)[b],
{
    let st = sched_start(d);
    let zi = zin(d, st);
    let zo = zout(d, 0);
    let m = mid0(d);
    lemma_zin_desc(d, st);
    lemma_zout_asc(d, 0);
    if dist_val(d) != 0 { axiom_top_bit(d); }
    let sc = sched(d);
    let n1 = 1 + zi.len();
    let n2 = n1 + m.len();
    assert forall|a: int, b: int| 0 <= a < b < sc.len() implies #[trigger] sc[a] != #[trigger] sc[b] by {
        // positions: 0 = start, [1, n1) = zoom-in (set bits below the start), [n1, n2) = bucket 0 if not named yet,
        // [n2, len) = zoom-out (clear bits above 0)
        if a == 0 {
            if 1 <= b < n1 { assert(sc[b] == zi[b - 1]); }
            else if n1 <= b < n2 { assert(sc[b] == m[b - n1]); }
            else { assert(sc[b] == zo[b - n2]); }
        } else if a < n1 {
            assert(sc[a] == zi[a - 1]);
            if b < n1 { assert(sc[b] == zi[b - 1]); }
            else if b < n2 { assert(sc[b] == m[b - n1]); }
            else { assert(sc[b] == zo[b - n2]); }
        } else if a < n2 {
            assert(sc[a] == m[a - n1]);
            assert(b >= n2);
            assert(sc[b] == zo[b - n2]);
        } else {
            assert(sc[a] == zo[a - n2]);
            assert(sc[b] == zo[b - n2]);
        }
    }
}

proof fn lemma_zout_step(d: Distance, i: nat)
    requires zout(d, i).len() > 0,
    ensures i < zout(d, i)[0] < 256, !dist_bit(d, zout(d, i)[0]), zout(d, zout(d, i)[0]) == zout(d, i).drop_first(),
    decreases 256 - i,
{
    if !dist_bit(d, i + 1) {
        assert((seq![i + 1] + zout(d, i + 1)).drop_first() =~= zout(d, i + 1));
    } else {
        lemma_zout_step(d, i + 1);
    }
}
/// An iterator over the bucket indices, in the order determined by the `Distance` of
/// a target from the `local_key`, such that the entries in the buckets are incrementally
/// further away from the target, starting with the bucket covering the target.
struct ClosestBucketsIter {
    /// The distance to the `local_key`.
    distance: Distance,
    /// The current state of the iterator.
    state: ClosestBucketsIterState,
    /// [port, K3, I] The bucket indices yielded so far.
    gyielded: Ghost<Seq<nat>>,
}

/// Operating states of a `ClosestBucketsIter`.
enum ClosestBucketsIterState {
    /// The starting state of the iterator yields the first bucket index and
    /// then transitions to `ZoomIn`.
    Start(BucketIndex),
    /// The iterator "zooms in" to yield the next bucket containing nodes that
    /// are incrementally closer to the local node but further from the `target`.
    /// These buckets are identified by a `1` in the corresponding bit position
    /// of the distance bit string. When bucket `0` is reached, the iterator
    /// transitions to `ZoomOut`.
    ZoomIn(BucketIndex),
    /// Once bucket `0` has been reached, the iterator starts "zooming out"
    /// to buckets containing nodes that are incrementally further away from
    /// both the local key and the target. These are identified by a `0` in
    /// the corresponding bit position of the distance bit string. When bucket
    /// `255` is reached, the iterator transitions to state `Done`.
    ZoomOut(BucketIndex),
    /// The iterator is in this state once it has visited all buckets.
    Done,
}

impl ClosestBucketsIter {
    /// [port, K3] What the schedule has yielded: distinct indices ([fix, KAD-08]: no exception for bucket 0); while
    /// zooming in, at least the current index and each a set bit of the distance (or the start at zero distance); while
    /// zooming out, a set bit or at most the current index.
    pub closed spec fn sched_inv(&self) -> bool {
        let y = self.gyielded@;
        &&& forall|k1: int, k2: int| 0 <= k1 < k2 < y.len() ==> #[trigger] y[k1] != #[trigger] y[k2]
        &&& forall|k: int| 0 <= k < y.len() ==> #[trigger] y[k] < 256
        &&& match self.state {
            ClosestBucketsIterState::Start(i) => y.len() == 0 && i.0 < 256
                && (dist_bit(self.distance, i.0 as nat) || i.0 == 0),
            ClosestBucketsIterState::ZoomIn(i) => 0 < i.0 < 256 && y.len() > 0 && y.last() == i.0 as nat // [fix, KAD-08] not at 0
                && forall|k: int| 0 <= k < y.len() ==> #[trigger] y[k] >= i.0 && (dist_bit(self.distance, y[k]) || y[k] == 0),
            ClosestBucketsIterState::ZoomOut(i) => i.0 < 256
                && forall|k: int| 0 <= k < y.len() ==> #[trigger] y[k] <= i.0 || dist_bit(self.distance, y[k]),
            ClosestBucketsIterState::Done => true,
        }
        // [port, K3] exactly the schedule's prefix, and what remains of it
        &&& match self.state {
            ClosestBucketsIterState::Start(i) => i.0 as nat == sched_start(self.distance),
            ClosestBucketsIterState::ZoomIn(i) =>
                y + zin(self.distance, i.0 as nat) + mid0(self.distance) + zout(self.distance, 0) == sched(self.distance),
            ClosestBucketsIterState::ZoomOut(i) => y + zout(self.distance, i.0 as nat) == sched(self.distance),
            ClosestBucketsIterState::Done => y == sched(self.distance),
        }
    }

    /// [port, K3] The distance the schedule follows.
    pub closed spec fn spec_distance(&self) -> Distance { self.distance }

    /// [port, K3] The bucket indices yielded so far.
    pub closed spec fn yielded(&self) -> Seq<nat> { self.gyielded@ }

    fn new(distance: Distance) -> (r: Self)
        ensures r.sched_inv(), r.yielded() == Seq::<nat>::empty(), r.spec_distance() == distance, // [port, K3] contract
    {
        let state = match BucketIndex::new(&distance) {
            Some(i) => ClosestBucketsIterState::Start(i),
            None => ClosestBucketsIterState::Start(BucketIndex(0)),
        };
        proof { if dist_val(distance) != 0 { axiom_top_bit(distance); } } // [port, K3]
        Self { distance, state, gyielded: Ghost(Seq::empty()) }
    }

    fn next_in(&self, i: BucketIndex) -> (r: Option<BucketIndex>)
        ensures // [port, K3] contract: the next set bit below `i`, the first of the zoom-in from `i`
            r matches Some(b) ==> b.0 < i.0 && dist_bit(self.distance, b.0 as nat),
            r is Some <==> zin(self.distance, i.0 as nat).len() > 0,
            r matches Some(b) ==> b.0 as nat == zin(self.distance, i.0 as nat)[0],
    {
        // [port, K3, T3] `(0..i.get()).rev().find_map(|i| ..)` -> the same downward search as a loop; `self.distance.0.bit(i)`
        // -> the forwarder `distance_bit` (T9-call)
        proof { use_type_invariant(&i); }
        let mut j = i.get();
        while j > 0
            invariant j <= i.0, i.0 < 256, zin(self.distance, i.0 as nat) == zin(self.distance, j as nat),
            decreases j,
        {
            j -= 1;
            if distance_bit(&self.distance, j) {
                return Some(BucketIndex(j));
            }
        }
        None
    }

    fn next_out(&self, i: BucketIndex) -> (r: Option<BucketIndex>)
        ensures // [port, K3] contract: the next clear bit above `i`, the first of the zoom-out from `i`
            r matches Some(b) ==> i.0 < b.0 < 256 && !dist_bit(self.distance, b.0 as nat),
            r is Some <==> zout(self.distance, i.0 as nat).len() > 0,
            r matches Some(b) ==> b.0 as nat == zout(self.distance, i.0 as nat)[0],
    {
        proof { use_type_invariant(&i); }
        // [port, K3, T3] `(i.get() + 1..NUM_BUCKETS).find_map(|i| ..)` -> the same upward search as a loop;
        // `self.distance.0.bit(i)` -> the forwarder `distance_bit` (T9-call)
        let mut j = i.get() + 1;
        while j < NUM_BUCKETS
            invariant i.0 < j, j <= 256, zout(self.distance, i.0 as nat) == zout(self.distance, (j - 1) as nat),
            decreases NUM_BUCKETS - j,
        {
            if !distance_bit(&self.distance, j) {
                return Some(BucketIndex(j));
            }
            j += 1;
        }
        None
    }
}

impl vstd::std_specs::iter::IteratorSpecImpl for ClosestBucketsIter { // [port, K3] not a prophetic iterator
    open spec fn obeys_prophetic_iter_laws(&self) -> bool { false }
    #[verifier::prophetic]
    open spec fn remaining(&self) -> Seq<BucketIndex> { Seq::empty() }
    #[verifier::prophetic]
    open spec fn produces(&self) -> Seq<bool> { Seq::empty() }
    open spec fn decrease(&self) -> Option<nat> { None }
    open spec fn peek(&self, index: int) -> Option<BucketIndex> { None }
}

impl Iterator for ClosestBucketsIter {
    type Item = BucketIndex;

    #[verifier::deprecated_postcondition_mut_ref_style(false)] // [port, K3]
    fn next(&mut self) -> (r: Option<Self::Item>)
        ensures // [port, K3] contract: a bucket not yielded before ([fix, KAD-08] bucket 0 included)
            old(self).sched_inv() ==> final(self).sched_inv(),
            old(self).sched_inv() ==> (r matches Some(b) ==> !old(self).yielded().contains(b.idx())
                && final(self).yielded() == old(self).yielded().push(b.idx())),
            r is None ==> final(self).yielded() == old(self).yielded(),
    {
        let ghost y0 = self.gyielded@; // [port, K3]
        let ghost d = self.distance;
        match self.state {
            ClosestBucketsIterState::Start(i) => {
                // [fix, KAD-08] at bucket 0 there is nothing to zoom in to: zooming in would yield bucket 0 again
                self.state = if i.get() == 0 {
                    ClosestBucketsIterState::ZoomOut(i)
                } else {
                    ClosestBucketsIterState::ZoomIn(i)
                };
                self.gyielded = Ghost(self.gyielded@.push(i.0 as nat)); // [port, K3, I]
                proof { if old(self).sched_inv() { // [port, K3]
                    assert(self.gyielded@ =~= seq![i.0 as nat]);
                    if i.0 == 0 { assert(zin(d, 0) =~= Seq::<nat>::empty()); assert(mid0(d) =~= Seq::<nat>::empty()); }
                    assert(self.gyielded@ + zin(d, i.0 as nat) + mid0(d) + zout(d, 0) =~= sched(d));
                } }
                Some(i)
            }
            ClosestBucketsIterState::ZoomIn(i) => {
                let ghost i0 = i.0 as nat; // [port, K3]
                if let Some(i) = self.next_in(i) {
                    // [fix, KAD-08] reaching bucket 0 ends the zoom-in: zooming in further would yield bucket 0 again
                    self.state = if i.get() == 0 {
                        ClosestBucketsIterState::ZoomOut(i)
                    } else {
                        ClosestBucketsIterState::ZoomIn(i)
                    };
                    self.gyielded = Ghost(self.gyielded@.push(i.0 as nat)); // [port, K3, I]
                    proof { if old(self).sched_inv() { // [port, K3]
                        lemma_zin_step(d, i0);
                        assert(zin(d, i0) =~= seq![i.0 as nat] + zin(d, i.0 as nat));
                        assert(self.gyielded@ + zin(d, i.0 as nat) =~= y0 + zin(d, i0));
                        assert(self.gyielded@ + zin(d, i.0 as nat) + mid0(d) + zout(d, 0)
                            =~= y0 + zin(d, i0) + mid0(d) + zout(d, 0));
                        if i.0 == 0 { // the zoom-in named bucket 0: bit 0 is set, `mid0` is empty
                            assert(zin(d, 0) =~= Seq::<nat>::empty());
                            assert(mid0(d) =~= Seq::<nat>::empty());
                            assert(self.gyielded@ + zout(d, 0) =~= sched(d));
                        }
                    } }
                    Some(i)
                } else {
                    let i = BucketIndex(0);
                    self.state = ClosestBucketsIterState::ZoomOut(i);
                    self.gyielded = Ghost(self.gyielded@.push(0)); // [port, K3, I]
                    proof { if old(self).sched_inv() { // [port, K3]
                        assert(zin(d, i0) =~= Seq::<nat>::empty());
                        // [fix, KAD-08] no set bit below `i0 > 0`, so bit 0 is clear; and the start is `y0[0] >= i0 > 0`
                        lemma_zin_contains(d, i0, 0);
                        assert(y0[0] >= i0);
                        assert(sched(d)[0] == (y0 + zin(d, i0) + mid0(d) + zout(d, 0))[0]);
                        assert(mid0(d) =~= seq![0nat]);
                        assert(self.gyielded@ + zout(d, 0) =~= y0 + zin(d, i0) + mid0(d) + zout(d, 0));
                    } }
                    Some(i)
                }
            }
            ClosestBucketsIterState::ZoomOut(i) => {
                let ghost i0 = i.0 as nat; // [port, K3]
                if let Some(i) = self.next_out(i) {
                    self.state = ClosestBucketsIterState::ZoomOut(i);
                    self.gyielded = Ghost(self.gyielded@.push(i.0 as nat)); // [port, K3, I]
                    proof { if old(self).sched_inv() { // [port, K3]
                        lemma_zout_step(d, i0);
                        assert(zout(d, i0) =~= seq![i.0 as nat] + zout(d, i.0 as nat));
                        assert(self.gyielded@ + zout(d, i.0 as nat) =~= y0 + zout(d, i0));
                    } }
                    Some(i)
                } else {
                    self.state = ClosestBucketsIterState::Done;
                    proof { if old(self).sched_inv() { assert(y0 + zout(d, i0) =~= y0); } } // [port, K3]
                    None
                }
            }
            ClosestBucketsIterState::Done => None,
        }
    }
}
} // verus! [port, K3]

impl<TTarget, TKey, TVal, TMap, TOut> Iterator for ClosestIter<'_, TTarget, TKey, TVal, TMap, TOut>
where
    TTarget: AsRef<KeyBytes>,
    TKey: Clone + AsRef<KeyBytes>,
    TVal: Clone,
    TMap: Fn((&Node<TKey, TVal>, NodeStatus)) -> TOut,
    TOut: AsRef<KeyBytes>,
{
    type Item = TOut;

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            let (mut buffer, bucket_index) = if let Some(mut iter) = self.iter.take() {
                if let Some(next) = iter.next() {
                    self.iter = Some(iter);
                    return Some(next);
                }

                let bucket_index = self.buckets_iter.next()?;

                // Reusing the same buffer so if there were any allocation, it only happen once over
                // a `ClosestIter` life.
                iter.buffer.clear();

                (iter.buffer, bucket_index)
            } else {
                let bucket_index = self.buckets_iter.next()?;

                // Allocation only occurs if `kbucket_size` is greater than `K_VALUE`.
                (SmallVec::with_capacity(self.bucket_size), bucket_index)
            };

            let bucket = &mut self.table.buckets[bucket_index.get()];
            if let Some(applied) = bucket.apply_pending() {
                self.table.applied_pending.push_back(applied)
            }

            buffer.extend(
                bucket
                    .iter()
                    .take(self.bucket_size)
                    .map(|e| (self.fmap)(e))
                    .map(Some),
            );
            buffer.sort_by(|a, b| {
                let a = a.as_ref().expect("just initialized");
                let b = b.as_ref().expect("just initialized");
                self.target
                    .as_ref()
                    .distance(a.as_ref())
                    .cmp(&self.target.as_ref().distance(b.as_ref()))
            });

            self.iter = Some(ClosestIterBuffer::new(buffer));
        }
    }
}

struct ClosestIterBuffer<TOut> {
    buffer: SmallVec<[Option<TOut>; K_VALUE.get()]>,
    index: usize,
}

impl<TOut> ClosestIterBuffer<TOut> {
    fn new(buffer: SmallVec<[Option<TOut>; K_VALUE.get()]>) -> Self {
        Self { buffer, index: 0 }
    }
}

impl<TOut> Iterator for ClosestIterBuffer<TOut> {
    type Item = TOut;

    fn next(&mut self) -> Option<Self::Item> {
        let entry = self.buffer.get_mut(self.index)?;
        self.index += 1;
        entry.take()
    }
}

verus! { // [port, K3]
/// A reference to a bucket.
pub struct KBucketRef<'a, TKey, TVal> {
    index: BucketIndex,
    bucket: &'a mut KBucket<TKey, TVal>,
}

impl<'a, TKey, TVal> KBucketRef<'a, TKey, TVal>
where
    TKey: Clone + AsRef<KeyBytes>,
    TVal: Clone,
{
    /// Returns the minimum inclusive and maximum inclusive distance for
    /// this bucket.
    #[verifier::external_body] // [port, K3] the `U256` arithmetic of `BucketIndex::range`; no obligation read
    pub fn range(&self) -> (Distance, Distance) {
        self.index.range()
    }
}
} // verus! [port, K3]

impl<'a, TKey, TVal> KBucketRef<'a, TKey, TVal>
where
    TKey: Clone + AsRef<KeyBytes>,
    TVal: Clone,
{
    /// Checks whether the bucket is empty.
    pub fn is_empty(&self) -> bool {
        self.num_entries() == 0
    }

    /// Returns the number of entries in the bucket.
    pub fn num_entries(&self) -> usize {
        self.bucket.num_entries()
    }

    /// Returns true if the bucket has a pending node.
    pub fn has_pending(&self) -> bool {
        self.bucket.pending().is_some_and(|n| !n.is_ready())
    }

    /// Tests whether the given distance falls into this bucket.
    pub fn contains(&self, d: &Distance) -> bool {
        BucketIndex::new(d).is_some_and(|i| i == self.index)
    }

    /// Generates a random distance that falls into this bucket.
    ///
    /// Together with a known key `a` (e.g. the local key), a random distance `d` for
    /// this bucket w.r.t `k` gives rise to the corresponding (random) key `b` s.t.
    /// the XOR distance between `a` and `b` is `d`. In other words, it gives
    /// rise to a random key falling into this bucket. See [`key::Key::for_distance`].
    pub fn rand_distance(&self, rng: &mut impl crate::ports::kad::shims::rand::Rng) -> Distance {
        self.index.rand_distance(rng)
    }

    /// Returns an iterator over the entries in the bucket.
    pub fn iter(&'a self) -> impl Iterator<Item = EntryRefView<'a, TKey, TVal>> {
        self.bucket.iter().map(move |(n, status)| EntryRefView {
            node: NodeRefView {
                key: &n.key,
                value: &n.value,
            },
            status,
        })
    }
}

#[cfg(test)]
mod tests {
    use crate::ports::kad::shims::libp2p_identity::PeerId;
    use quickcheck::*;

    use super::*;

    type TestTable = KBucketsTable<KeyBytes, ()>;

    impl Arbitrary for TestTable {
        fn arbitrary(g: &mut Gen) -> TestTable {
            let local_key = Key::from(PeerId::random());
            let timeout = Duration::from_secs(g.gen_range(1..360));
            let mut config = KBucketConfig::default();
            config.set_pending_timeout(timeout);
            let bucket_size = config.bucket_size;
            let mut table = TestTable::new(local_key.into(), config);
            let mut num_total = g.gen_range(0..100);
            for (i, b) in &mut table.buckets.iter_mut().enumerate().rev() {
                let ix = BucketIndex(i);
                let num = g.gen_range(0..usize::min(bucket_size, num_total) + 1);
                num_total -= num;
                for _ in 0..num {
                    let distance = ix.rand_distance(&mut crate::ports::kad::shims::rand::rng());
                    let key = local_key.for_distance(distance);
                    let node = Node { key, value: () };
                    let status = NodeStatus::arbitrary(g);
                    match b.insert(node, status) {
                        InsertResult::Inserted => {}
                        _ => panic!(),
                    }
                }
            }
            table
        }
    }

    #[test]
    fn buckets_are_non_overlapping_and_exhaustive() {
        let local_key = Key::from(PeerId::random());
        let timeout = Duration::from_secs(0);
        let mut config = KBucketConfig::default();
        config.set_pending_timeout(timeout);
        let mut table = KBucketsTable::<KeyBytes, ()>::new(local_key.into(), config);

        let mut prev_max = U256::from(0);

        for bucket in table.iter() {
            let (min, max) = bucket.range();
            assert_eq!(Distance(prev_max + U256::from(1)), min);
            prev_max = max.0;
        }

        assert_eq!(U256::MAX, prev_max);
    }

    #[test]
    fn bucket_contains_range() {
        fn prop(ix: u8) {
            let index = BucketIndex(ix as usize);
            let mut config = KBucketConfig::default();
            config.set_pending_timeout(Duration::from_secs(0));
            let mut bucket = KBucket::<Key<PeerId>, ()>::new(config);
            let bucket_ref = KBucketRef {
                index,
                bucket: &mut bucket,
            };

            let (min, max) = bucket_ref.range();

            assert!(min <= max);

            assert!(bucket_ref.contains(&min));
            assert!(bucket_ref.contains(&max));

            if min != Distance(0.into()) {
                // ^ avoid underflow
                assert!(!bucket_ref.contains(&Distance(min.0 - 1)));
            }

            if max != Distance(U256::MAX) {
                // ^ avoid overflow
                assert!(!bucket_ref.contains(&Distance(max.0 + 1)));
            }
        }

        quickcheck(prop as fn(_));
    }

    #[test]
    fn rand_distance() {
        fn prop(ix: u8) -> bool {
            let d = BucketIndex(ix as usize).rand_distance(&mut crate::ports::kad::shims::rand::rng());
            let n = d.0;
            let b = U256::from(2);
            let e = U256::from(ix);
            let lower = b.pow(e);
            let upper = b.checked_pow(e + U256::from(1)).unwrap_or(U256::MAX) - U256::from(1);
            lower <= n && n <= upper
        }
        quickcheck(prop as fn(_) -> _);
    }

    #[test]
    fn entry_inserted() {
        let local_key = Key::from(PeerId::random());
        let other_id = Key::from(PeerId::random());

        let mut table = KBucketsTable::<_, ()>::new(local_key, KBucketConfig::default());
        if let Some(Entry::Absent(entry)) = table.entry(&other_id) {
            match entry.insert((), NodeStatus::Connected) {
                InsertResult::Inserted => (),
                _ => panic!(),
            }
        } else {
            panic!()
        }

        let res = table.closest_keys(&other_id).collect::<Vec<_>>();
        assert_eq!(res.len(), 1);
        assert_eq!(res[0], other_id);
    }

    #[test]
    fn entry_self() {
        let local_key = Key::from(PeerId::random());
        let mut table = KBucketsTable::<_, ()>::new(local_key, KBucketConfig::default());

        assert!(table.entry(&local_key).is_none())
    }

    #[test]
    fn closest() {
        let local_key = Key::from(PeerId::random());
        let mut table = KBucketsTable::<_, ()>::new(local_key, KBucketConfig::default());
        let mut count = 0;
        loop {
            if count == 100 {
                break;
            }
            let key = Key::from(PeerId::random());
            if let Some(Entry::Absent(e)) = table.entry(&key) {
                match e.insert((), NodeStatus::Connected) {
                    InsertResult::Inserted => count += 1,
                    _ => continue,
                }
            } else {
                panic!("entry exists")
            }
        }

        let mut expected_keys: Vec<_> = table
            .buckets
            .iter()
            .flat_map(|t| t.iter().map(|(n, _)| n.key))
            .collect();

        for _ in 0..10 {
            let target_key = Key::from(PeerId::random());
            let keys = table.closest_keys(&target_key).collect::<Vec<_>>();
            // The list of keys is expected to match the result of a full-table scan.
            expected_keys.sort_by_key(|k| k.distance(&target_key));
            assert_eq!(keys, expected_keys);
        }
    }

    #[test]
    fn applied_pending() {
        let local_key = Key::from(PeerId::random());
        let mut config = KBucketConfig::default();
        config.set_pending_timeout(Duration::from_millis(1));
        let mut table = KBucketsTable::<_, ()>::new(local_key, config);
        let expected_applied;
        let full_bucket_index;
        loop {
            let key = Key::from(PeerId::random());
            if let Some(Entry::Absent(e)) = table.entry(&key) {
                match e.insert((), NodeStatus::Disconnected) {
                    InsertResult::Full => {
                        if let Some(Entry::Absent(e)) = table.entry(&key) {
                            match e.insert((), NodeStatus::Connected) {
                                InsertResult::Pending { disconnected } => {
                                    expected_applied = AppliedPending {
                                        inserted: Node { key, value: () },
                                        evicted: Some(Node {
                                            key: disconnected,
                                            value: (),
                                        }),
                                    };
                                    full_bucket_index = BucketIndex::new(&key.distance(&local_key));
                                    break;
                                }
                                _ => panic!(),
                            }
                        } else {
                            panic!()
                        }
                    }
                    _ => continue,
                }
            } else {
                panic!("entry exists")
            }
        }

        // Expire the timeout for the pending entry on the full bucket.`
        let full_bucket = &mut table.buckets[full_bucket_index.unwrap().get()];
        let elapsed = Instant::now().checked_sub(Duration::from_secs(1)).unwrap();
        full_bucket.pending_mut().unwrap().set_ready_at(elapsed);

        match table.entry(&expected_applied.inserted.key) {
            Some(Entry::Present(_, NodeStatus::Connected)) => {}
            x => panic!("Unexpected entry: {x:?}"),
        }

        match table.entry(&expected_applied.evicted.as_ref().unwrap().key) {
            Some(Entry::Absent(_)) => {}
            x => panic!("Unexpected entry: {x:?}"),
        }

        assert_eq!(Some(expected_applied), table.take_applied_pending());
        assert_eq!(None, table.take_applied_pending());
    }

    #[test]
    fn count_nodes_between() {
        fn prop(mut table: TestTable, target: Key<PeerId>) -> bool {
            let num_to_target = table.count_nodes_between(&target);
            let distance = table.local_key.distance(&target);
            let base2 = U256::from(2);
            let mut iter = ClosestBucketsIter::new(distance);
            iter.all(|i| {
                // Flip the distance bit related to the bucket.
                let d = Distance(distance.0 ^ (base2.pow(U256::from(i.get()))));
                let k = table.local_key.for_distance(d);
                if distance.0.bit(i.get()) {
                    // Bit flip `1` -> `0`, the key must be closer than `target`.
                    d < distance && table.count_nodes_between(&k) <= num_to_target
                } else {
                    // Bit flip `0` -> `1`, the key must be farther than `target`.
                    d > distance && table.count_nodes_between(&k) >= num_to_target
                }
            })
        }

        QuickCheck::new()
            .tests(10)
            .quickcheck(prop as fn(_, _) -> _)
    }

    // [fix, KAD-08] a regression test: the closest-buckets schedule names each bucket once, and a key at distance one
    // (in bucket 0) is returned once. Before the fix bucket 0 came twice when bit 0 of the distance is set.
    #[test]
    fn closest_buckets_visit_each_bucket_once() {
        for d in [0u64, 1, 2, 3, 6, 7, 0x8000_0001] {
            let indices: Vec<_> = ClosestBucketsIter::new(Distance(U256::from(d))).map(|i| i.get()).collect();
            let mut seen = indices.clone();
            seen.sort();
            seen.dedup();
            assert_eq!(seen.len(), indices.len(), "distance {d}: a bucket named twice: {indices:?}");
            assert_eq!(indices.len(), NUM_BUCKETS, "distance {d}");
        }
        let local = KeyBytes::new(b"distance-one".as_slice());
        let one = local.for_distance(Distance(U256::from(1)));
        let mut table = KBucketsTable::<KeyBytes, ()>::new(local, KBucketConfig::default());
        match table.entry(&one).unwrap() {
            Entry::Absent(e) => assert!(matches!(e.insert((), NodeStatus::Disconnected), InsertResult::Inserted)),
            _ => panic!(),
        }
        assert_eq!(table.closest_keys(&one).filter(|k| *k == one).count(), 1);
    }
}
