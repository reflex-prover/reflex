//! Port of rust-libp2p `protocols/kad/src/record/store/memory.rs` (pinned: third_party/libp2p-kad.lock).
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
    collections::{HashMap, HashSet, hash_map, hash_set},
    iter,
};

use crate::ports::kad::shims::smallvec::SmallVec;

use super::*;
use crate::ports::kad::kbucket;
use vstd::prelude::*; // [port, K2]

verus! { // [port, K2] the store's types are visible to the verifier
/// In-memory implementation of a `RecordStore`.
pub struct MemoryStore {
    /// The identity of the peer owning the store.
    local_key: kbucket::Key<PeerId>,
    /// The configuration of the store.
    config: MemoryStoreConfig,
    /// The stored (regular) records.
    records: HashMap<Key, Record>,
    /// The stored provider records.
    providers: HashMap<Key, SmallVec<[ProviderRecord; K_VALUE.get()]>>,
    /// The set of all provider records for the node identified by `local_key`.
    ///
    /// Must be kept in sync with `providers`.
    provided: HashSet<ProviderRecord>,
    /// [port, K3-2b, I] The provider records by class (key, provider): the trait's `providers_view`.
    gpv: Ghost<Map<(crate::protocol::Kademlia::types::Key, crate::protocol::Kademlia::types::PeerId), ProviderRecord>>,
}

/// Configuration for a `MemoryStore`.
#[derive(Debug, Clone)]
pub struct MemoryStoreConfig {
    /// The maximum number of records.
    pub max_records: usize,
    /// The maximum size of record values, in bytes.
    pub max_value_bytes: usize,
    /// The maximum number of providers stored for a key.
    ///
    /// This should match up with the chosen replication factor.
    pub max_providers_per_key: usize,
    /// The maximum number of provider records for which the
    /// local node is the provider.
    pub max_provided_keys: usize,
}
} // verus! [port, K2]

impl Default for MemoryStoreConfig {
    fn default() -> Self {
        Self {
            max_records: 1024,
            max_value_bytes: 65 * 1024,
            max_provided_keys: 1024,
            max_providers_per_key: K_VALUE.get(),
        }
    }
}

impl MemoryStore {
    /// Creates a new `MemoryRecordStore` with a default configuration.
    pub fn new(local_id: PeerId) -> Self {
        Self::with_config(local_id, Default::default())
    }


    /// Retains the records satisfying a predicate.
    pub fn retain<F>(&mut self, f: F)
    where
        F: FnMut(&Key, &mut Record) -> bool,
    {
        self.records.retain(f);
    }
}

verus! { // [port, K3] the trait shell enters `verus!` so that it can define the trait's views; it stays
         // unverified (`external`: its associated types name std iterator types), its methods forward
#[verifier::external]
impl RecordStore for MemoryStore {
    /// [port, K3] The stored records by the spec's key (KG1: `key_view` is injective on the stored keys).
    /// [K3-2b] The inherent view, which the verified methods below are proved against.
    open spec fn records_view(&self) -> Map<crate::protocol::Kademlia::types::Key, Record> {
        self.records_view_m()
    }

    /// [port, K3] The local node.
    open spec fn owner_rank(&self) -> crate::protocol::Kademlia::types::PeerId {
        self.owner_rank_m()
    }

    /// [port, K3-2b] The provider records by class (the ghost record the verified methods keep).
    open spec fn providers_view(&self) -> Map<(crate::protocol::Kademlia::types::Key, crate::protocol::Kademlia::types::PeerId), ProviderRecord> {
        self.providers_view_m()
    }

    type RecordsIter<'a> =
        iter::Map<hash_map::Values<'a, Key, Record>, fn(&'a Record) -> Cow<'a, Record>>;

    type ProvidedIter<'a> = iter::Map<
        hash_set::Iter<'a, ProviderRecord>,
        fn(&'a ProviderRecord) -> Cow<'a, ProviderRecord>,
    >;

    fn get(&self, k: &Key) -> Option<Cow<'_, Record>> {
        // [port, K3-2b, T13-shell] the body is the inherent method of the same name, verified below
        MemoryStore::get(self, k)
    }

    fn put(&mut self, r: Record) -> Result<()> {
        // [port, K2, T13-shell] the body is the inherent method of the same name, verified below
        MemoryStore::put(self, r)
    }

    fn remove(&mut self, k: &Key) {
        // [port, K2, T13-shell] the body is the inherent method of the same name, verified below
        MemoryStore::remove(self, k)
    }

    fn records(&self) -> Self::RecordsIter<'_> {
        self.records.values().map(Cow::Borrowed)
    }

    fn add_provider(&mut self, record: ProviderRecord) -> Result<()> {
        // [port, K2, T13-shell] the body is the inherent method of the same name, verified below
        MemoryStore::add_provider(self, record)
    }

    fn providers(&self, key: &Key) -> Vec<ProviderRecord> {
        // [port, K2, T13-shell] the body is the inherent method of the same name, verified below
        MemoryStore::providers(self, key)
    }

    fn provided(&self) -> Self::ProvidedIter<'_> {
        self.provided.iter().map(Cow::Borrowed)
    }

    fn remove_provider(&mut self, key: &Key, provider: &PeerId) {
        // [port, K2, T13-shell] the body is the inherent method of the same name, verified below
        MemoryStore::remove_provider(self, key, provider)
    }
}
} // verus! [port, K3]

verus! { // [port, K3-2b] the store's views and their algebra
/// [port, K3-2b] Records by the spec's key (KG1: `key_view` is injective).
pub open spec fn rv(m: Map<Key, Record>) -> Map<crate::protocol::Kademlia::types::Key, Record> {
    Map::new(m.dom().map(|k: Key| crate::ports::kad::surface::views::key_view(k)),
        |sk: crate::protocol::Kademlia::types::Key| m[choose|k: Key| #[trigger] m.contains_key(k) && crate::ports::kad::surface::views::key_view(k) == sk])
}

proof fn lemma_rv_insert(m: Map<Key, Record>, k: Key, r: Record)
    ensures rv(m.insert(k, r)) == rv(m).insert(crate::ports::kad::surface::views::key_view(k), r),
{
    broadcast use crate::ports::kad::record::axiom_key_view_injective;
    let a = rv(m.insert(k, r));
    let b = rv(m).insert(crate::ports::kad::surface::views::key_view(k), r);
    assert forall|sk: crate::protocol::Kademlia::types::Key| a.contains_key(sk) <==> b.contains_key(sk) by {
        if a.contains_key(sk) {
            let k2 = choose|k2: Key| #[trigger] m.insert(k, r).dom().contains(k2) && crate::ports::kad::surface::views::key_view(k2) == sk;
            if k2 != k { assert(m.contains_key(k2)); assert(m.dom().map(|k: Key| crate::ports::kad::surface::views::key_view(k)).contains(crate::ports::kad::surface::views::key_view(k2))); }
        }
        if b.contains_key(sk) && sk != crate::ports::kad::surface::views::key_view(k) {
            let k2 = choose|k2: Key| #[trigger] m.dom().contains(k2) && crate::ports::kad::surface::views::key_view(k2) == sk;
            assert(m.insert(k, r).contains_key(k2));
            assert(m.insert(k, r).dom().map(|k: Key| crate::ports::kad::surface::views::key_view(k)).contains(crate::ports::kad::surface::views::key_view(k2)));
        }
        if sk == crate::ports::kad::surface::views::key_view(k) {
            assert(m.insert(k, r).contains_key(k));
            assert(m.insert(k, r).dom().map(|k: Key| crate::ports::kad::surface::views::key_view(k)).contains(crate::ports::kad::surface::views::key_view(k)));
        }
    }
    assert(a =~= b);
}

proof fn lemma_rv_remove(m: Map<Key, Record>, k: Key)
    ensures rv(m.remove(k)) == rv(m).remove(crate::ports::kad::surface::views::key_view(k)),
{
    broadcast use crate::ports::kad::record::axiom_key_view_injective;
    let a = rv(m.remove(k));
    let b = rv(m).remove(crate::ports::kad::surface::views::key_view(k));
    assert forall|sk: crate::protocol::Kademlia::types::Key| a.contains_key(sk) <==> b.contains_key(sk) by {
        if a.contains_key(sk) {
            let k2 = choose|k2: Key| #[trigger] m.remove(k).dom().contains(k2) && crate::ports::kad::surface::views::key_view(k2) == sk;
            assert(m.contains_key(k2));
            assert(m.dom().map(|k: Key| crate::ports::kad::surface::views::key_view(k)).contains(crate::ports::kad::surface::views::key_view(k2)));
        }
        if b.contains_key(sk) {
            let k2 = choose|k2: Key| #[trigger] m.dom().contains(k2) && crate::ports::kad::surface::views::key_view(k2) == sk;
            assert(m.remove(k).contains_key(k2));
            assert(m.remove(k).dom().map(|k: Key| crate::ports::kad::surface::views::key_view(k)).contains(crate::ports::kad::surface::views::key_view(k2)));
        }
    }
    assert(a =~= b);
}

proof fn lemma_rv_get(m: Map<Key, Record>, k: Key)
    ensures
        rv(m).contains_key(crate::ports::kad::surface::views::key_view(k)) == m.contains_key(k),
        m.contains_key(k) ==> rv(m)[crate::ports::kad::surface::views::key_view(k)] == m[k],
{
    broadcast use crate::ports::kad::record::axiom_key_view_injective;
    if rv(m).contains_key(crate::ports::kad::surface::views::key_view(k)) {
        let k2 = choose|k2: Key| #[trigger] m.dom().contains(k2) && crate::ports::kad::surface::views::key_view(k2) == crate::ports::kad::surface::views::key_view(k);
        assert(k2 == k);
    }
    if m.contains_key(k) {
        assert(m.dom().map(|k: Key| crate::ports::kad::surface::views::key_view(k)).contains(crate::ports::kad::surface::views::key_view(k)));
    }
}

/// [port, K3-2b] A provider record's class: what `ProviderRecord`'s `Eq` and `Hash` compare (the key, the provider).
pub open spec fn class(p: ProviderRecord) -> (crate::protocol::Kademlia::types::Key, crate::protocol::Kademlia::types::PeerId) {
    (crate::ports::kad::surface::views::key_view(p.key), crate::ports::kad::surface::views::peer_rank(p.provider))
}

/// [port, K3-2b] Trusted (std's `HashSet` under `ProviderRecord`'s `Eq` and `Hash`, which compare the class only): the
/// records a set holds, by class.
pub uninterp spec fn pset(s: HashSet<ProviderRecord>) -> Map<(crate::protocol::Kademlia::types::Key, crate::protocol::Kademlia::types::PeerId), ProviderRecord>;

/// [port, K3-2b, T9-call] `s.remove(p)`: the record of `p`'s class leaves the set.
#[verifier::external_body]
fn pset_remove_k3(s: &mut HashSet<ProviderRecord>, p: &ProviderRecord) -> (r: bool)
    ensures pset(*s) == pset(*old(s)).remove(class(*p)), r == pset(*old(s)).contains_key(class(*p)),
{
    s.remove(p)
}

/// [port, K3-2b, T9-call] `s.insert(p)`: `p` enters the set unless one of its class is there (std keeps that one).
#[verifier::external_body]
fn pset_insert_k3(s: &mut HashSet<ProviderRecord>, p: ProviderRecord) -> (r: bool)
    ensures
        pset(*old(s)).contains_key(class(p)) ==> pset(*s) == pset(*old(s)),
        !pset(*old(s)).contains_key(class(p)) ==> pset(*s) == pset(*old(s)).insert(class(p), p),
        r == !pset(*old(s)).contains_key(class(p)),
{
    s.insert(p)
}

/// [port, K3-2b, T9-call] `HashSet::default()`: an empty set.
#[verifier::external_body]
fn pset_new_k3() -> (r: HashSet<ProviderRecord>)
    ensures pset(r) == Map::<(crate::protocol::Kademlia::types::Key, crate::protocol::Kademlia::types::PeerId), ProviderRecord>::empty(),
{
    HashSet::default()
}

type PKey = (crate::protocol::Kademlia::types::Key, crate::protocol::Kademlia::types::PeerId);
type PList = SmallVec<[ProviderRecord; K_VALUE.get()]>;

/// [port, K3-2b] `MemoryStore::wf_m` over its parts: the provider lists `pm`, the ghost record by class `pv`, the
/// owner's set `ps`.
pub open spec fn wf_parts(pm: Map<Key, PList>, pv: Map<PKey, ProviderRecord>, ps: Map<PKey, ProviderRecord>,
    owner: crate::protocol::Kademlia::types::PeerId) -> bool {
    &&& forall|k: Key, i: int| pm.contains_key(k) && 0 <= i < pm[k]@.len() ==> (#[trigger] pm[k]@[i]).key == k
    &&& forall|k: Key, i: int, j: int| pm.contains_key(k) && 0 <= i < pm[k]@.len() && 0 <= j < pm[k]@.len()
            && crate::ports::kad::surface::views::peer_rank((#[trigger] pm[k]@[i]).provider) == crate::ports::kad::surface::views::peer_rank((#[trigger] pm[k]@[j]).provider)
            ==> i == j
    &&& forall|k: Key, i: int| pm.contains_key(k) && 0 <= i < pm[k]@.len()
            ==> pv.contains_key(class(#[trigger] pm[k]@[i])) && pv[class(pm[k]@[i])] == pm[k]@[i]
    &&& forall|c: PKey| #[trigger] pv.contains_key(c) ==> exists|k: Key, i: int| pm.contains_key(k) && 0 <= i < pm[k]@.len() && #[trigger] class(pm[k]@[i]) == c
    &&& forall|c: PKey| #[trigger] ps.contains_key(c) <==> pv.contains_key(c) && c.1 == owner
    &&& forall|c: PKey| #[trigger] ps.contains_key(c) ==> ps[c] == pv[c]
}

/// [port, K3-2b] A class in `pv` whose key is `k` comes from `k`'s list.
proof fn lemma_class_of_key(pm: Map<Key, PList>, pv: Map<PKey, ProviderRecord>, ps: Map<PKey, ProviderRecord>,
    owner: crate::protocol::Kademlia::types::PeerId, k: Key, c: PKey)
    requires wf_parts(pm, pv, ps, owner), pv.contains_key(c), c.0 == crate::ports::kad::surface::views::key_view(k),
    ensures pm.contains_key(k), exists|i: int| 0 <= i < pm[k]@.len() && #[trigger] class(pm[k]@[i]) == c,
{
    broadcast use crate::ports::kad::record::axiom_key_view_injective;
    let (k2, i) = choose|k2: Key, i: int| pm.contains_key(k2) && 0 <= i < pm[k2]@.len() && #[trigger] class(pm[k2]@[i]) == c;
    assert(pm[k2]@[i].key == k2);
    assert(k2 == k);
}

/// [port, K3-2b] A list for a key not yet present, empty.
proof fn lemma_wf_new_list(pm: Map<Key, PList>, pv: Map<PKey, ProviderRecord>, ps: Map<PKey, ProviderRecord>,
    owner: crate::protocol::Kademlia::types::PeerId, k: Key, l: PList)
    requires wf_parts(pm, pv, ps, owner), l@.len() == 0,
    ensures wf_parts(pm.insert(k, l), pv, ps, owner) || pm.contains_key(k),
{
    if !pm.contains_key(k) {
        let pm2 = pm.insert(k, l);
        assert forall|c: PKey| #[trigger] pv.contains_key(c) implies exists|k3: Key, i: int| pm2.contains_key(k3) && 0 <= i < pm2[k3]@.len() && #[trigger] class(pm2[k3]@[i]) == c by {
            let (k2, i) = choose|k2: Key, i: int| pm.contains_key(k2) && 0 <= i < pm[k2]@.len() && #[trigger] class(pm[k2]@[i]) == c;
            assert(k2 != k);
            assert(pm2[k2] == pm[k2]);
        }
    }
}

/// [port, K3-2b] The record at `i` of `k`'s list replaced by one of its class (an in-place update).
proof fn lemma_wf_update(pm: Map<Key, PList>, pv: Map<PKey, ProviderRecord>, ps: Map<PKey, ProviderRecord>,
    owner: crate::protocol::Kademlia::types::PeerId, k: Key, i: int, rec: ProviderRecord, l2: PList, ps2: Map<PKey, ProviderRecord>)
    requires wf_parts(pm, pv, ps, owner), pm.contains_key(k), 0 <= i < pm[k]@.len(),
        rec.key == k, rec.provider == pm[k]@[i].provider, l2@ == pm[k]@.update(i, rec),
        ps2 == (if class(rec).1 == owner { ps.remove(class(rec)).insert(class(rec), rec) } else { ps }),
    ensures wf_parts(pm.insert(k, l2), pv.insert(class(rec), rec), ps2, owner),
{
    broadcast use crate::ports::kad::record::axiom_key_view_injective;
    let pm2 = pm.insert(k, l2);
    let pv2 = pv.insert(class(rec), rec);
    assert(class(pm[k]@[i]) == class(rec));
    assert forall|k3: Key, j: int| pm2.contains_key(k3) && 0 <= j < pm2[k3]@.len()
        implies pv2.contains_key(class(#[trigger] pm2[k3]@[j])) && pv2[class(pm2[k3]@[j])] == pm2[k3]@[j] by {
        if k3 == k && j != i {
            assert(pm2[k3]@[j] == pm[k]@[j]);
            if class(pm[k]@[j]) == class(rec) { assert(pm[k]@[j].provider == pm[k]@[i].provider || crate::ports::kad::surface::views::peer_rank(pm[k]@[j].provider) == crate::ports::kad::surface::views::peer_rank(pm[k]@[i].provider)); }
        } else if k3 != k {
            assert(pm2[k3] == pm[k3]);
            if class(pm[k3]@[j]) == class(rec) { assert(pm[k3]@[j].key == k3); }
        }
    }
    assert forall|c: PKey| #[trigger] pv2.contains_key(c) implies exists|k3: Key, j: int| pm2.contains_key(k3) && 0 <= j < pm2[k3]@.len() && #[trigger] class(pm2[k3]@[j]) == c by {
        if c == class(rec) {
            assert(class(pm2[k]@[i]) == c);
        } else {
            let (k2, j) = choose|k2: Key, j: int| pm.contains_key(k2) && 0 <= j < pm[k2]@.len() && #[trigger] class(pm[k2]@[j]) == c;
            if k2 == k { assert(j != i); assert(class(pm2[k]@[j]) == c); } else { assert(pm2[k2] == pm[k2]); }
        }
    }
}

/// [port, K3-2b] A record of a new class pushed onto `k`'s list.
proof fn lemma_wf_push(pm: Map<Key, PList>, pv: Map<PKey, ProviderRecord>, ps: Map<PKey, ProviderRecord>,
    owner: crate::protocol::Kademlia::types::PeerId, k: Key, rec: ProviderRecord, l2: PList, ps2: Map<PKey, ProviderRecord>)
    requires wf_parts(pm, pv, ps, owner), pm.contains_key(k), rec.key == k, !pv.contains_key(class(rec)),
        l2@ == pm[k]@.push(rec),
        ps2 == (if class(rec).1 == owner { ps.insert(class(rec), rec) } else { ps }),
    ensures wf_parts(pm.insert(k, l2), pv.insert(class(rec), rec), ps2, owner),
{
    broadcast use crate::ports::kad::record::axiom_key_view_injective;
    let pm2 = pm.insert(k, l2);
    let pv2 = pv.insert(class(rec), rec);
    let n = pm[k]@.len() as int;
    assert forall|j: int| 0 <= j < n implies crate::ports::kad::surface::views::peer_rank((#[trigger] pm[k]@[j]).provider)
        != crate::ports::kad::surface::views::peer_rank(rec.provider) by {
        assert(pv.contains_key(class(pm[k]@[j])));
    }
    assert forall|k3: Key, j: int| pm2.contains_key(k3) && 0 <= j < pm2[k3]@.len()
        implies pv2.contains_key(class(#[trigger] pm2[k3]@[j])) && pv2[class(pm2[k3]@[j])] == pm2[k3]@[j] by {
        if k3 == k && j < n {
            assert(pm2[k3]@[j] == pm[k]@[j]);
            assert(pv.contains_key(class(pm[k]@[j])));
        } else if k3 != k {
            assert(pm2[k3] == pm[k3]);
            assert(pv.contains_key(class(pm[k3]@[j])));
        }
    }
    assert forall|c: PKey| #[trigger] pv2.contains_key(c) implies exists|k3: Key, j: int| pm2.contains_key(k3) && 0 <= j < pm2[k3]@.len() && #[trigger] class(pm2[k3]@[j]) == c by {
        if c == class(rec) {
            assert(class(pm2[k]@[n]) == c);
        } else {
            let (k2, j) = choose|k2: Key, j: int| pm.contains_key(k2) && 0 <= j < pm[k2]@.len() && #[trigger] class(pm[k2]@[j]) == c;
            if k2 == k { assert(class(pm2[k]@[j]) == c); } else { assert(pm2[k2] == pm[k2]); }
        }
    }
}

/// [port, K3-2b] The record at `i` of `k`'s list removed.
proof fn lemma_wf_remove(pm: Map<Key, PList>, pv: Map<PKey, ProviderRecord>, ps: Map<PKey, ProviderRecord>,
    owner: crate::protocol::Kademlia::types::PeerId, k: Key, i: int, l2: PList, ps2: Map<PKey, ProviderRecord>)
    requires wf_parts(pm, pv, ps, owner), pm.contains_key(k), 0 <= i < pm[k]@.len(), l2@ == pm[k]@.remove(i),
        ps2 == (if class(pm[k]@[i]).1 == owner { ps.remove(class(pm[k]@[i])) } else { ps }),
    ensures wf_parts(pm.insert(k, l2), pv.remove(class(pm[k]@[i])), ps2, owner),
{
    broadcast use crate::ports::kad::record::axiom_key_view_injective;
    let pm2 = pm.insert(k, l2);
    let c0 = class(pm[k]@[i]);
    let pv2 = pv.remove(c0);
    assert forall|k3: Key, j: int| pm2.contains_key(k3) && 0 <= j < pm2[k3]@.len()
        implies pv2.contains_key(class(#[trigger] pm2[k3]@[j])) && pv2[class(pm2[k3]@[j])] == pm2[k3]@[j] by {
        if k3 == k {
            let j0 = if j < i { j } else { j + 1 };
            assert(pm2[k3]@[j] == pm[k]@[j0]);
            assert(j0 != i);
            assert(pv.contains_key(class(pm[k]@[j0])));
        } else {
            assert(pm2[k3] == pm[k3]);
            assert(pv.contains_key(class(pm[k3]@[j])));
            if class(pm[k3]@[j]) == c0 { assert(pm[k3]@[j].key == k3); }
        }
    }
    assert forall|c: PKey| #[trigger] pv2.contains_key(c) implies exists|k3: Key, j: int| pm2.contains_key(k3) && 0 <= j < pm2[k3]@.len() && #[trigger] class(pm2[k3]@[j]) == c by {
        let (k2, j) = choose|k2: Key, j: int| pm.contains_key(k2) && 0 <= j < pm[k2]@.len() && #[trigger] class(pm[k2]@[j]) == c;
        if k2 == k {
            assert(j != i);
            let j2 = if j < i { j } else { j - 1 };
            assert(class(pm2[k]@[j2]) == c);
        } else { assert(pm2[k2] == pm[k2]); }
    }
}

/// [port, K3-2b] An empty list removed.
proof fn lemma_wf_drop_empty(pm: Map<Key, PList>, pv: Map<PKey, ProviderRecord>, ps: Map<PKey, ProviderRecord>,
    owner: crate::protocol::Kademlia::types::PeerId, k: Key)
    requires wf_parts(pm, pv, ps, owner), pm.contains_key(k), pm[k]@.len() == 0,
    ensures wf_parts(pm.remove(k), pv, ps, owner),
{
    let pm2 = pm.remove(k);
    assert forall|c: PKey| #[trigger] pv.contains_key(c) implies exists|k3: Key, j: int| pm2.contains_key(k3) && 0 <= j < pm2[k3]@.len() && #[trigger] class(pm2[k3]@[j]) == c by {
        let (k2, j) = choose|k2: Key, j: int| pm.contains_key(k2) && 0 <= j < pm[k2]@.len() && #[trigger] class(pm[k2]@[j]) == c;
        assert(k2 != k);
        assert(pm2[k2] == pm[k2]);
    }
}

impl MemoryStore {
    /// [port, K3-2b] The provider records by class (the trait's `providers_view`).
    pub closed spec fn providers_view_m(&self) -> Map<(crate::protocol::Kademlia::types::Key, crate::protocol::Kademlia::types::PeerId), ProviderRecord> {
        self.gpv@
    }

    /// [port, K3-2b] The store's invariant (it holds from `with_config` on, and every method keeps it): each key's
    /// provider list holds records for that key, each provider once; the ghost record by class is exactly the lists'
    /// records; the set of the owner's own records (`provided`) is the ghost record's part for the owner.
    pub closed spec fn wf_m(&self) -> bool {
        wf_parts(self.providers@, self.gpv@, pset(self.provided), self.owner_rank_m())
    }

    /// [port, K3-2b] Everything but the providers is as in `o`.
    pub closed spec fn same_records(&self, o: &Self) -> bool {
        self.records == o.records && self.local_key == o.local_key && self.config == o.config
    }

    /// [port, K3-2b] The stored records by the spec's key (the trait's `records_view`).
    pub closed spec fn records_view_m(&self) -> Map<crate::protocol::Kademlia::types::Key, Record> { rv(self.records@) }

    /// [port, K3-2b] The local node (the trait's `owner_rank`).
    pub closed spec fn owner_rank_m(&self) -> crate::protocol::Kademlia::types::PeerId {
        crate::ports::kad::surface::views::peer_rank(self.local_key.spec_preimage())
    }

    /// [port, K3-2b] Everything but the records is as in `o`.
    pub closed spec fn same_but_records(&self, o: &Self) -> bool {
        self.providers == o.providers && self.provided == o.provided && self.local_key == o.local_key && self.config == o.config
            && self.gpv == o.gpv
    }

    /// [port, K3-2b] The owner's own records the store keeps apart (`provided`), by class.
    pub closed spec fn provided_m(&self) -> Map<PKey, ProviderRecord> { pset(self.provided) }

    /// [port, K3-2b] What `provided` yields (the set's records) meets the trait's contract for it (`provided_owned_k3`,
    /// KG5): each is the stored record of its key for the owner. (That a `HashSet`'s iterator yields its records is std's.)
    pub proof fn lemma_provided_conforms(&self)
        requires self.wf_m(),
        ensures forall|c: PKey| #[trigger] self.provided_m().contains_key(c) ==> ({
            let x = self.provided_m()[c];
            &&& self.providers_view_m().contains_key((crate::ports::kad::surface::views::key_view(x.key), self.owner_rank_m()))
            &&& self.providers_view_m()[(crate::ports::kad::surface::views::key_view(x.key), self.owner_rank_m())] == x
        }),
    {
        let pm = self.providers@;
        let pv = self.gpv@;
        assert forall|c: PKey| #[trigger] pset(self.provided).contains_key(c) implies ({
            let x = pset(self.provided)[c];
            &&& pv.contains_key((crate::ports::kad::surface::views::key_view(x.key), self.owner_rank_m()))
            &&& pv[(crate::ports::kad::surface::views::key_view(x.key), self.owner_rank_m())] == x
        }) by {
            assert(pv.contains_key(c));
            let (k, i) = choose|k: Key, i: int| pm.contains_key(k) && 0 <= i < pm[k]@.len() && #[trigger] class(pm[k]@[i]) == c;
            assert(pv[class(pm[k]@[i])] == pm[k]@[i]);
            assert(class(pv[c]) == c);
        }
    }

    /// [port, K3-2b] The store's invariant is about the providers only.
    pub proof fn lemma_wf_records(&self, o: &Self)
        requires o.wf_m(), self.same_but_records(o),
        ensures self.wf_m(), self.providers_view_m() == o.providers_view_m(), self.owner_rank_m() == o.owner_rank_m(),
    {
    }
}
} // verus! [port, K3-2b]

verus! { // [port, K2, T13-shell] the trait's method bodies, verbatim but for the T3 rewrites marked
broadcast use {crate::ports::kad::record::axiom_key_key_model, vstd::std_specs::hash::axiom_random_state_builds_valid_hashers,
    vstd::std_specs::hash::axiom_has_resolved_entry, vstd::std_specs::hash::axiom_has_resolved_vacant_entry,
    vstd::std_specs::hash::axiom_has_resolved_occupied_entry, crate::ports::kad::surface::views::axiom_views_injective,
    crate::ports::kad::shims::libp2p_identity::axiom_peer_bytes_injective, crate::ports::hash_wf::group_tables_wf}; // group_tables_wf: [trusted, Verus 0.2026.12] see ports/hash_wf.rs // [port, K3-2b]
impl MemoryStore {
    /// [port, K3-2b] the trait's `get`, verified against its contract (KG5 for this store)
    pub fn get(&self, k: &Key) -> (r: Option<Cow<'_, Record>>)
        ensures
            match r {
                Some(c) => self.records_view_m().contains_key(crate::ports::kad::surface::views::key_view(*k))
                    && crate::ports::kad::shims::std_specs::cow_rec(c) == self.records_view_m()[crate::ports::kad::surface::views::key_view(*k)],
                None => !self.records_view_m().contains_key(crate::ports::kad::surface::views::key_view(*k)),
            },
    {
        proof { lemma_rv_get(self.records@, *k); }
        // [port, K3-2b, T3] `self.records.get(k).map(Cow::Borrowed)` (a function as a value) -> a `match`
        match self.records.get(k) {
            Some(r) => Some(Cow::Borrowed(r)),
            None => None,
        }
    }

    pub fn put(&mut self, r: Record) -> (res: Result<()>)
        ensures // [port, K3-2b] the trait's contract (KG5 for this store)
            res is Ok ==> self.records_view_m() == old(self).records_view_m().insert(crate::ports::kad::surface::views::key_view(r.key), r),
            res is Err ==> self.records_view_m() == old(self).records_view_m(),
            self.same_but_records(&*old(self)),
    {
        let ghost r0 = r; // [port, K3-2b, I]
        proof { lemma_rv_insert(self.records@, r.key, r); }
        if r.value.len() >= self.config.max_value_bytes {
            return Err(Error::ValueTooLarge);
        }

        let num_records = self.records.len();

        match self.records.entry(r.key.clone()) {
            hash_map::Entry::Occupied(mut e) => {
                e.insert(r);
            }
            hash_map::Entry::Vacant(e) => {
                if num_records >= self.config.max_records {
                    proof { // [port, K3-2b] the entry is dropped: the map stays
                        assert(has_resolved(e));
                        assert(!old(self).records@.contains_key(r.key));
                        assert(old(self).records@.remove(r.key) =~= old(self).records@);
                    }
                    return Err(Error::MaxRecords);
                }
                e.insert(r);
            }
        }

        Ok(())
    }
    pub fn remove(&mut self, k: &Key)
        ensures // [port, K3-2b] the trait's contract (KG5 for this store)
            self.records_view_m() == old(self).records_view_m().remove(crate::ports::kad::surface::views::key_view(*k)),
            self.same_but_records(&*old(self)),
    {
        proof { lemma_rv_remove(self.records@, *k); }
        self.records.remove(k);
    }
    /// Creates a new `MemoryRecordStore` with the given configuration.
    /// [port, K3-2b] enters `verus!`
    pub fn with_config(local_id: PeerId, config: MemoryStoreConfig) -> (r: Self)
        ensures // [port, K3-2b] contract
            r.wf_m(), r.owner_rank_m() == crate::ports::kad::surface::views::peer_rank(local_id),
            r.records_view_m() == Map::<crate::protocol::Kademlia::types::Key, Record>::empty(),
            r.providers_view_m() == Map::<(crate::protocol::Kademlia::types::Key, crate::protocol::Kademlia::types::PeerId), ProviderRecord>::empty(),
    {
        let r = MemoryStore {
            local_key: kbucket::Key::from(local_id),
            config,
            records: HashMap::new(), // [port, K3-2b, T9-call] `HashMap::default()` -> `HashMap::new()` (the same empty map)
            provided: pset_new_k3(), // [port, K3-2b, T9-call] `HashSet::default()`
            providers: HashMap::new(), // [port, K3-2b, T9-call] `HashMap::default()` -> `HashMap::new()`
            gpv: Ghost(Map::empty()), // [port, K3-2b, I]
        };
        proof { assert(r.records@ =~= Map::<Key, Record>::empty()); assert(rv(r.records@) =~= Map::empty()); }
        r
    }

    #[verifier::spinoff_prover] // [port, K3-2b] a separate solver
    pub fn add_provider(&mut self, record: ProviderRecord) -> (res: Result<()>)
        requires old(self).wf_m(), // [port, K3-2b] contract: the trait's (KG5 for this store)
        ensures
            self.wf_m(), self.same_records(&*old(self)),
            res is Err ==> self.providers_view_m() == old(self).providers_view_m(),
            res is Ok ==> self.providers_view_m() == old(self).providers_view_m()
                || self.providers_view_m() == old(self).providers_view_m().insert(class(record), record),
            res is Ok && crate::ports::kad::surface::views::peer_rank(record.provider) == self.owner_rank_m() ==>
                self.providers_view_m() == old(self).providers_view_m().insert(class(record), record),
    {
        let num_keys = self.providers.len();

        // Obtain the entry
        let providers = match self.providers.entry(record.key.clone()) {
            e @ hash_map::Entry::Occupied(_) => e,
            e @ hash_map::Entry::Vacant(_) => {
                if self.config.max_provided_keys == num_keys {
                    proof { assert(has_resolved(e)); assert(old(self).providers@.remove(record.key) =~= old(self).providers@); }
                    return Err(Error::MaxProvidedKeys);
                }
                e
            }
        }
        .or_insert(Default::default()); // [port, K3-2b, T3] `.or_insert_with(Default::default)` -> `.or_insert(Default::default())`

        let ghost l0 = providers@; // [port, K3-2b, I] the key's list before
        let ghost lv = *providers;
        let ghost pm0 = old(self).providers@;
        let ghost pv0 = old(self).gpv@;
        let ghost ps0 = pset(old(self).provided);
        let ghost own = old(self).owner_rank_m();
        let ghost k = record.key;
        let ghost pm1 = pm0.insert(k, lv);
        proof {
            // the key's list is there now (an empty one if the key was absent)
            if pm0.contains_key(k) {
                assert(lv == pm0[k]);
                assert(pm1 =~= pm0);
            } else {
                assert(lv@.len() == 0);
                lemma_wf_new_list(pm0, pv0, ps0, own, k, lv);
            }
            assert(wf_parts(pm1, pv0, ps0, own));
        }
        // [port, K2, T3] `for p in providers.iter_mut()` -> the same traversal by index
        let mut i: usize = 0;
        #[verifier::loop_isolation(false)] // [port, K3-2b] the facts before the loop stay
        while i < providers.len()
            invariant 0 <= i <= providers@.len(),
                providers@ == l0, *providers == lv, // [port, K3-2b]
                self.provided == old(self).provided, self.gpv == old(self).gpv,
                forall|j: int| 0 <= j < i ==> crate::ports::kad::surface::views::peer_rank((#[trigger] l0[j]).provider)
                    != crate::ports::kad::surface::views::peer_rank(record.provider),
            decreases providers@.len() - i,
        {
            if providers[i].provider == record.provider {
                proof { assert(l0[i as int].provider == record.provider); assert(class(l0[i as int]) == class(record)); }
                // In-place update of an existing provider record.
                if self.local_key.preimage() == &record.provider {
                    pset_remove_k3(&mut self.provided, &providers[i]); // [port, K3-2b, T9-call] `self.provided.remove(..)`
                    pset_insert_k3(&mut self.provided, record.clone()); // [port, K3-2b, T9-call] `self.provided.insert(..)`
                }
                self.gpv = Ghost(self.gpv@.insert(class(record), record)); // [port, K3-2b, I]
                let ghost rec = record;
                providers[i] = record;
                proof {
                    lemma_wf_update(pm1, pv0, ps0, own, k, i as int, rec, *providers, pset(self.provided));
                    assert(pm1.insert(k, *providers) =~= self.providers@);
                    assert(has_resolved(providers)); // [port, K3-2b] the list's borrow ends here
                }
                return Ok(());
            }
            i += 1;
        }

        // If the providers list is full, we ignore the new provider.
        // This strategy can mitigate Sybil attacks, in which an attacker
        // floods the network with fake provider records.
        if providers.len() == self.config.max_providers_per_key {
            proof {
                assert(has_resolved(providers)); // [port, K3-2b] the list's borrow ends here
                assert(*providers == lv);
                assert(self.providers@ =~= pm1);
            }
            // [fix, KAD-07] The local node's own record is not ignored silently: `start_providing` would report success
            // while the store keeps no record of the node providing the key (upstream returned `Ok(())` here too).
            if self.local_key.preimage() == &record.provider {
                return Err(Error::MaxProvidersPerKey);
            }
            return Ok(());
        }

        // Otherwise, insert the new provider record.
        proof {
            // no record of the new one's class is stored: it would be in the key's list
            if pv0.contains_key(class(record)) {
                lemma_class_of_key(pm1, pv0, ps0, own, k, class(record));
                let q = choose|q: int| 0 <= q < pm1[k]@.len() && #[trigger] class(pm1[k]@[q]) == class(record);
                assert(crate::ports::kad::surface::views::peer_rank(l0[q].provider) == crate::ports::kad::surface::views::peer_rank(record.provider));
            }
        }
        if self.local_key.preimage() == &record.provider {
            pset_insert_k3(&mut self.provided, record.clone()); // [port, K3-2b, T9-call] `self.provided.insert(..)`
        }
        self.gpv = Ghost(self.gpv@.insert(class(record), record)); // [port, K3-2b, I]
        let ghost rec = record;
        providers.push(record);
        proof {
            lemma_wf_push(pm1, pv0, ps0, own, k, rec, *providers, pset(self.provided));
            assert(pm1.insert(k, *providers) =~= self.providers@);
            assert(has_resolved(providers)); // [port, K3-2b] the list's borrow ends here
        }

        Ok(())
    }
    pub fn providers(&self, key: &Key) -> (r: Vec<ProviderRecord>)
        requires self.wf_m(), // [port, K3-2b] contract: the trait's (KG5 for this store)
        ensures
            forall|i: int| 0 <= i < r@.len() ==> self.providers_view_m().contains_key((crate::ports::kad::surface::views::key_view(*key),
                crate::ports::kad::surface::views::peer_rank((#[trigger] r@[i]).provider)))
                && self.providers_view_m()[(crate::ports::kad::surface::views::key_view(*key), crate::ports::kad::surface::views::peer_rank(r@[i].provider))] == r@[i],
            r@.map_values(|p: ProviderRecord| crate::ports::kad::surface::views::peer_rank(p.provider)).no_duplicates(),
    {
        // [port, K2, T3] `.map_or_else(Vec::new, |ps| ps.clone().into_vec())` -> the same as a `match`
        match self.providers.get(key) {
            Some(ps) => ps.clone().into_vec(),
            None => Vec::new(),
        }
    }
    #[verifier::spinoff_prover] // [port, K3-2b] a separate solver
    pub fn remove_provider(&mut self, key: &Key, provider: &PeerId)
        requires old(self).wf_m(), // [port, K3-2b] contract: the trait's (KG5 for this store)
        ensures
            self.wf_m(), self.same_records(&*old(self)),
            self.providers_view_m() == old(self).providers_view_m().remove(
                (crate::ports::kad::surface::views::key_view(*key), crate::ports::kad::surface::views::peer_rank(*provider))),
    {
        let ghost pm0 = old(self).providers@;
        let ghost pv0 = old(self).gpv@;
        let ghost ps0 = pset(old(self).provided);
        let ghost own = old(self).owner_rank_m();
        let ghost c = (crate::ports::kad::surface::views::key_view(*key), crate::ports::kad::surface::views::peer_rank(*provider));
        // [port, K3-2b, T3] `if let Occupied(mut e) = ..` -> a `match` whose other arm does nothing (it resolves the
        // vacant entry, ghost only)
        match self.providers.entry(key.clone()) { hash_map::Entry::Occupied(mut e) => {
            let providers = e.get_mut();
            let ghost l0 = providers@; // [port, K3-2b, I]
            let ghost lv = *providers;
            // [port, K2, T3] `providers.iter().position(|p| &p.provider == provider)` -> the same search by index
            let mut position: Option<usize> = None;
            let mut j: usize = 0;
            while j < providers.len()
                invariant 0 <= j <= providers@.len(), position matches Some(q) ==> q < providers@.len(),
                    providers@ == l0, // [port, K3-2b]
                    position is None ==> forall|q: int| 0 <= q < j ==> (#[trigger] l0[q]).provider != *provider,
                    position matches Some(q) ==> l0[q as int].provider == *provider,
                ensures position is None ==> j as int == l0.len(), // [port, K3-2b]
                decreases providers@.len() - j,
            {
                if &providers[j].provider == provider {
                    position = Some(j);
                    break;
                }
                j += 1;
            }
            let ghost pm1 = pm0; // the list is the key's
            proof { if position is None { assert(j as int == l0.len()); } assert(pm0[*key] == lv); }
            if let Some(i) = position {
                let ghost ib = i as int;
                let p = providers.remove(i);
                if &p.provider == self.local_key.preimage() {
                    pset_remove_k3(&mut self.provided, &p); // [port, K3-2b, T9-call] `self.provided.remove(..)`
                }
                self.gpv = Ghost(self.gpv@.remove(class(p))); // [port, K3-2b, I]
                proof {
                    assert(pm0[*key] == lv);
                    lemma_wf_remove(pm0, pv0, ps0, own, *key, ib, *providers, pset(self.provided));
                    assert(class(p) == c);
                }
            } else {
                proof {
                    // no record of the class is stored: it would be in the key's list
                    if pv0.contains_key(c) {
                        lemma_class_of_key(pm0, pv0, ps0, own, *key, c);
                        let q = choose|q: int| 0 <= q < pm0[*key]@.len() && #[trigger] class(pm0[*key]@[q]) == c;
                        assert(l0[q].provider != *provider);
                    }
                    assert(pv0.remove(c) =~= pv0);
                    assert(pm0.insert(*key, *providers) =~= pm0);
                }
            }
            let ghost pm2 = pm0.insert(*key, *providers);
            proof { assert(wf_parts(pm2, self.gpv@, pset(self.provided), own)); }
            if providers.is_empty() {
                e.remove();
                proof { lemma_wf_drop_empty(pm2, self.gpv@, pset(self.provided), own, *key); assert(pm2.remove(*key) =~= self.providers@); }
            } else {
                proof { assert(has_resolved(e)); assert(pm2 =~= self.providers@); } // [port, K3-2b, I]
            }
        } hash_map::Entry::Vacant(v) => {
            proof { // [port, K3-2b, I] the entry is dropped: the map stays; no record of the class is stored
                assert(has_resolved(v));
                assert(pm0.remove(*key) =~= pm0);
                if pv0.contains_key(c) { lemma_class_of_key(pm0, pv0, ps0, own, *key, c); }
                assert(pv0.remove(c) =~= pv0);
            }
        } }
    }
}
} // verus! [port, K2]


#[cfg(test)]
mod tests {
    use quickcheck::*;

    use super::*;
    use crate::ports::kad::SHA_256_MH;

    fn random_multihash() -> Multihash<64> {
        Multihash::wrap(SHA_256_MH, &crate::ports::kad::shims::rand::random::<[u8; 32]>()).unwrap()
    }
    #[test]
    fn put_get_remove_record() {
        fn prop(r: Record) {
            let mut store = MemoryStore::new(PeerId::random());
            assert!(store.put(r.clone()).is_ok());
            assert_eq!(Some(Cow::Borrowed(&r)), store.get(&r.key));
            store.remove(&r.key);
            assert!(store.get(&r.key).is_none());
        }
        quickcheck(prop as fn(_))
    }

    #[test]
    fn add_get_remove_provider() {
        fn prop(r: ProviderRecord) {
            let mut store = MemoryStore::new(PeerId::random());
            assert!(store.add_provider(r.clone()).is_ok());
            assert!(store.providers(&r.key).contains(&r));
            store.remove_provider(&r.key, &r.provider);
            assert!(!store.providers(&r.key).contains(&r));
        }
        quickcheck(prop as fn(_))
    }

    #[test]
    fn provided() {
        let id = PeerId::random();
        let mut store = MemoryStore::new(id);
        let key = random_multihash();
        let rec = ProviderRecord::new(key, id, Vec::new());
        assert!(store.add_provider(rec.clone()).is_ok());
        assert_eq!(
            vec![Cow::Borrowed(&rec)],
            store.provided().collect::<Vec<_>>()
        );
        store.remove_provider(&rec.key, &id);
        assert_eq!(store.provided().count(), 0);
    }

    #[test]
    fn update_provider() {
        let mut store = MemoryStore::new(PeerId::random());
        let key = random_multihash();
        let prv = PeerId::random();
        let mut rec = ProviderRecord::new(key, prv, Vec::new());
        assert!(store.add_provider(rec.clone()).is_ok());
        assert_eq!(vec![rec.clone()], store.providers(&rec.key).to_vec());
        rec.expires = Some(Instant::now());
        assert!(store.add_provider(rec.clone()).is_ok());
        assert_eq!(vec![rec.clone()], store.providers(&rec.key).to_vec());
    }

    #[test]
    fn update_provided() {
        let prv = PeerId::random();
        let mut store = MemoryStore::new(prv);
        let key = random_multihash();
        let mut rec = ProviderRecord::new(key, prv, Vec::new());
        assert!(store.add_provider(rec.clone()).is_ok());
        assert_eq!(
            vec![Cow::Borrowed(&rec)],
            store.provided().collect::<Vec<_>>()
        );
        rec.expires = Some(Instant::now());
        assert!(store.add_provider(rec.clone()).is_ok());
        assert_eq!(
            vec![Cow::Borrowed(&rec)],
            store.provided().collect::<Vec<_>>()
        );
    }

    #[test]
    fn max_providers_per_key() {
        let config = MemoryStoreConfig::default();
        let key = kbucket::Key::new(Key::from(random_multihash()));

        let mut store = MemoryStore::with_config(PeerId::random(), config.clone());
        let peers = (0..config.max_providers_per_key)
            .map(|_| PeerId::random())
            .collect::<Vec<_>>();
        for peer in peers {
            let rec = ProviderRecord::new(key.preimage().clone(), peer, Vec::new());
            assert!(store.add_provider(rec).is_ok());
        }

        // The new provider cannot be added because the key is already saturated.
        let peer = PeerId::random();
        let rec = ProviderRecord::new(key.preimage().clone(), peer, Vec::new());
        assert!(store.add_provider(rec.clone()).is_ok());
        assert!(!store.providers(&rec.key).contains(&rec));
    }

    #[test]
    fn max_provided_keys() {
        let mut store = MemoryStore::new(PeerId::random());
        for _ in 0..store.config.max_provided_keys {
            let key = random_multihash();
            let prv = PeerId::random();
            let rec = ProviderRecord::new(key, prv, Vec::new());
            let _ = store.add_provider(rec);
        }
        let key = random_multihash();
        let prv = PeerId::random();
        let rec = ProviderRecord::new(key, prv, Vec::new());
        match store.add_provider(rec) {
            Err(Error::MaxProvidedKeys) => {}
            _ => panic!("Unexpected result"),
        }
    }

    // [fix, KAD-07] a regression test: with the key's provider list full, the local node's own record is refused
    // instead of dropped with `Ok`; a remote one is still ignored.
    #[test]
    fn own_provider_refused_when_list_full() {
        let local = PeerId::random();
        let config = MemoryStoreConfig { max_providers_per_key: 1, ..Default::default() };
        let mut store = MemoryStore::with_config(local, config);
        let key = Key::new(&b"full");
        store.add_provider(ProviderRecord::new(key.clone(), PeerId::random(), vec![])).unwrap();
        assert!(store.add_provider(ProviderRecord::new(key.clone(), PeerId::random(), vec![])).is_ok(),
            "a remote provider is ignored, as before");
        assert!(store.add_provider(ProviderRecord::new(key.clone(), local, vec![])).is_err(),
            "the local node's own record is refused, not dropped");
        assert_eq!(store.provided().count(), 0);
    }
}
