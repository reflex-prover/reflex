//! [K2] Trusted specifications of std functions the port calls that vstd does not specify. Each is
//! the std function itself; the contract is the weakest the exec obligations need (K2 proves no
//! functional property of these calls).
use vstd::prelude::*;
#[allow(unused_imports)]
use vstd::std_specs::cmp::OrdSpec; // [K3]

verus! {

/// `Entry::or_insert_with`: the entry's value, inserted from `default()` when vacant.
pub assume_specification<'a, K, V, A: core::alloc::Allocator, F: FnOnce() -> V>[
    std::collections::hash_map::Entry::<'a, K, V, A>::or_insert_with
](e: std::collections::hash_map::Entry<'a, K, V, A>, default: F) -> &'a mut V;

/// `Cow` reads through to the borrowed or owned value.
pub assume_specification<'a, 'b, B: ?Sized + ToOwned>[ <std::borrow::Cow<'a, B> as std::ops::Deref>::deref ](
    c: &'b std::borrow::Cow<'a, B>) -> &'b B;

/// `Cow::into_owned` yields the owned value (signature-level: the copy is not related to the
/// borrowed value here; no K2 obligation reads it).
pub assume_specification<'a, B: ?Sized + ToOwned>[ std::borrow::Cow::<'a, B>::into_owned ](
    c: std::borrow::Cow<'a, B>) -> <B as ToOwned>::Owned;

/// [K3] The record a `Cow<Record>` stands for. (The generic `Cow` specifications above stay signature-level: an
/// `assume_specification` is global, and stating more there perturbs proofs elsewhere in the crate.)
pub open spec fn cow_rec<'a>(c: std::borrow::Cow<'a, crate::ports::kad::record::Record>) -> crate::ports::kad::record::Record {
    match c { std::borrow::Cow::Borrowed(x) => *x, std::borrow::Cow::Owned(x) => x }
}

/// [K3] `&*c` for a `Cow<Record>` (auto-deref at a method call): the record it stands for; the call sites use this
/// forward (T9-call).
#[verifier::external_body]
pub fn cow_record_ref<'a, 'b>(c: &'b std::borrow::Cow<'a, crate::ports::kad::record::Record>) -> (r: &'b crate::ports::kad::record::Record)
    ensures *r == cow_rec(*c),
{
    &**c
}

/// [K3] `c.into_owned()` for a `Cow<Record>`: the record it stands for (the borrowed one cloned, `Record`'s clone
/// copying); the call sites use this forward (T9-call).
#[verifier::external_body]
pub fn cow_record_owned<'a>(c: std::borrow::Cow<'a, crate::ports::kad::record::Record>) -> (r: crate::ports::kad::record::Record)
    ensures r == cow_rec(c),
{
    c.into_owned()
}

/// `x.to_owned()` on a `Clone` type: std's blanket `impl<T: Clone> ToOwned for T` is `x.clone()`. [K3]
pub assume_specification<T: Clone>[ <T as ToOwned>::to_owned ](t: &T) -> (r: T)
    ensures call_ensures(T::clone, (t,), r);

/// `Duration::from_secs`: a duration of exactly `secs` whole seconds. (With `axiom_max_dur_secs`, at most
/// `u32::MAX` seconds can be added to a clock reading.)
pub assume_specification[ std::time::Duration::from_secs ](secs: u64) -> (r: std::time::Duration)
    ensures super::web_time::dur_secs(r) == secs;

/// `Duration::as_secs`: the whole seconds.
pub assume_specification[ std::time::Duration::as_secs ](d: &std::time::Duration) -> (r: u64)
    ensures r == super::web_time::dur_secs(*d);

/// [fix, KAD-11] `Duration::is_zero`: a duration of no ticks (std's contract, in the clock's units, KG3).
pub assume_specification[ std::time::Duration::is_zero ](d: &std::time::Duration) -> (r: bool)
    ensures r == (super::web_time::dur_ticks(*d) == 0);

/// [fix, KAD-05] `Duration::subsec_nanos`: the fractional part in nanoseconds, below one second (std's contract).
pub assume_specification[ std::time::Duration::subsec_nanos ](d: &std::time::Duration) -> (r: u32)
    ensures r < 1_000_000_000;

// `HashMap::get_mut` is specified once for the crate, in `ports::raftrs::shims` (an
// `assume_specification` is global); the kad port uses that one and its `axiom_key_of`.

/// [perf, P-K2] Trusted (std's `BTreeMap::iter_mut`): the entries in increasing key order, each value lent mutably once.
/// `remaining` are the keys still to come, `orig` the map when the walk began, `fin` the map when the loan ends (a
/// prophecy): a value lent ends as its loan does, a value not lent keeps its value (`finish`). It replaces the
/// one-descent-per-entry forward `btree_next_mut` (finding P-K2: a tree descent per step where std's iterator steps in
/// constant time).
#[verifier::external_body]
#[verifier::reject_recursive_types(Key)]
#[verifier::reject_recursive_types(Value)]
pub struct BTreeIterMutK<'a, Key, Value> { it: std::collections::btree_map::IterMut<'a, Key, Value> }

impl<'a, Key, Value> BTreeIterMutK<'a, Key, Value> {
    pub uninterp spec fn remaining(&self) -> Seq<Key>;
    pub uninterp spec fn orig(&self) -> Map<Key, Value>;
    #[verifier::prophetic]
    pub uninterp spec fn fin(&self) -> Map<Key, Value>;

    /// `it.next()`: the next entry in key order.
    #[verifier::external_body]
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn next(&mut self) -> (r: Option<(&'a Key, &'a mut Value)>)
        ensures
            final(self).orig() == old(self).orig(), final(self).fin() == old(self).fin(),
            match r {
                Some((k, v)) => old(self).remaining().len() > 0 && *k == old(self).remaining()[0]
                    && final(self).remaining() == old(self).remaining().drop_first()
                    && *v == old(self).orig()[*k] && *final(v) == old(self).fin()[*k],
                None => old(self).remaining().len() == 0 && final(self).remaining() == old(self).remaining(),
            },
    {
        self.it.next()
    }

    /// The end of the walk (the iterator is dropped): the values not lent keep their values.
    #[verifier::external_body]
    pub fn finish(self)
        ensures forall|i: int| 0 <= i < self.remaining().len() ==>
            self.fin()[#[trigger] self.remaining()[i]] == self.orig()[self.remaining()[i]],
    {}
}

/// [perf, P-K2] Trusted (std's `HashMap::iter_mut`): the entries in the map's iteration order, each value lent mutably
/// once; `remaining`, `orig`, `fin` as for `BTreeIterMutK`. It replaces the K3 forward `hash_keys` in `QueryPool::poll`
/// (a pass over the map, an allocation and a hash lookup per entry on every call: finding P-K2).
#[verifier::external_body]
#[verifier::reject_recursive_types(Key)]
#[verifier::reject_recursive_types(Value)]
pub struct HashIterMutK<'a, Key, Value> { it: std::collections::hash_map::IterMut<'a, Key, Value> }

impl<'a, Key, Value> HashIterMutK<'a, Key, Value> {
    pub uninterp spec fn remaining(&self) -> Seq<Key>;
    pub uninterp spec fn orig(&self) -> Map<Key, Value>;
    #[verifier::prophetic]
    pub uninterp spec fn fin(&self) -> Map<Key, Value>;

    /// `it.next()`: the next entry in the map's iteration order.
    #[verifier::external_body]
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn next(&mut self) -> (r: Option<(&'a Key, &'a mut Value)>)
        ensures
            final(self).orig() == old(self).orig(), final(self).fin() == old(self).fin(),
            match r {
                Some((k, v)) => old(self).remaining().len() > 0 && *k == old(self).remaining()[0]
                    && final(self).remaining() == old(self).remaining().drop_first()
                    && *v == old(self).orig()[*k] && *final(v) == old(self).fin()[*k],
                None => old(self).remaining().len() == 0 && final(self).remaining() == old(self).remaining(),
            },
    {
        self.it.next()
    }

    /// The end of the walk (the iterator is dropped): the values not lent keep their values.
    #[verifier::external_body]
    pub fn finish(self)
        ensures forall|i: int| 0 <= i < self.remaining().len() ==>
            self.fin()[#[trigger] self.remaining()[i]] == self.orig()[self.remaining()[i]],
    {}
}

/// [perf, P-K2] `m.iter_mut()` (T9-call): see `HashIterMutK`.
#[verifier::external_body]
#[verifier::deprecated_postcondition_mut_ref_style(false)]
pub fn hash_iter_mut<'a, Key: Eq + std::hash::Hash, Value, S: std::hash::BuildHasher>(m: &'a mut std::collections::HashMap<Key, Value, S>)
    -> (r: HashIterMutK<'a, Key, Value>)
    ensures
        r.orig() == old(m)@, final(m)@ == r.fin(), r.fin().dom() == old(m)@.dom(),
        r.remaining().to_set() == old(m)@.dom(), r.remaining().no_duplicates(),
{
    HashIterMutK { it: m.iter_mut() }
}

/// [perf, P-K2] When a walk over a map has ended, the map (`fin`, the loan's prophecy) is as the walk left it (`cur`):
/// the values lent (`keys` before `k`) ended as `cur` has them, the others kept their values.
pub proof fn lemma_walk_ended<Key, Value>(keys: Seq<Key>, orig: Map<Key, Value>, fin: Map<Key, Value>, cur: Map<Key, Value>, k: int)
    requires
        keys.to_set() == orig.dom(), 0 <= k <= keys.len(), fin.dom() == orig.dom(), cur.dom() == orig.dom(),
        forall|j: int| 0 <= j < k ==> fin[#[trigger] keys[j]] == cur[keys[j]],
        forall|j: int| k <= j < keys.len() ==> cur[#[trigger] keys[j]] == orig[keys[j]],
        forall|i: int| 0 <= i < keys.skip(k).len() ==> fin[#[trigger] keys.skip(k)[i]] == orig[keys.skip(k)[i]],
    ensures fin == cur,
{
    assert forall|d: Key| #[trigger] fin.contains_key(d) implies fin[d] == cur[d] by {
        assert(keys.to_set().contains(d));
        let j = choose|j: int| 0 <= j < keys.len() && keys[j] == d;
        if j >= k { assert(keys.skip(k)[j - k] == d); }
    }
    assert(fin =~= cur);
}

/// [perf, P-K2] `m.iter_mut()` (T9-call): see `BTreeIterMutK`.
#[verifier::external_body]
#[verifier::deprecated_postcondition_mut_ref_style(false)]
pub fn btree_iter_mut<'a, Key: Ord, Value>(m: &'a mut std::collections::BTreeMap<Key, Value>) -> (r: BTreeIterMutK<'a, Key, Value>)
    ensures
        r.orig() == old(m)@, final(m)@ == r.fin(), r.fin().dom() == old(m)@.dom(),
        r.remaining().to_set() == old(m)@.dom(), r.remaining().no_duplicates(),
        forall|i: int, j: int| 0 <= i < j < r.remaining().len()
            ==> (#[trigger] r.remaining()[i]).cmp_spec(#[trigger] &r.remaining()[j]) is Less,
{
    BTreeIterMutK { it: m.iter_mut() }
}

/// [K7-1] `it.len()` for the bootstrap's targets (`ExactSizeIterator::len` of a `vec::IntoIter`); the count only goes
/// into the progress event (T9-call).
#[verifier::external_body]
pub fn into_iter_len_k3<T>(it: &std::vec::IntoIter<T>) -> usize
{
    it.len()
}

/// [K7-1, KG36] `it.next()` for the bootstrap's targets (T9-call). Trusted: the targets the bootstrap walks are peers'
/// keys (`kbucket::Key::from(PeerId::random())`, built in the trusted walk `Behaviour::bootstrap_targets_k3`, and the
/// iterator is consumed only here), so a target is an honest key.
#[verifier::external_body]
pub fn next_target_k3(it: &mut std::vec::IntoIter<crate::ports::kad::kbucket::Key<crate::ports::kad::shims::libp2p_identity::PeerId>>)
    -> (r: Option<crate::ports::kad::kbucket::Key<crate::ports::kad::shims::libp2p_identity::PeerId>>)
    ensures r matches Some(k) ==> crate::ports::kad::kbucket::honest_key(k),
{
    it.next()
}

/// [K3] Trusted: `QueryId`'s `Eq` and `Hash` are those of the `usize` it wraps (derived), so it obeys vstd's key
/// model for hash maps.
pub broadcast proof fn axiom_query_id_key_model()
    ensures #[trigger] vstd::std_specs::hash::obeys_key_model::<crate::ports::kad::QueryId>(),
{ admit(); }

/// `m.get_mut(k)` on a `BTreeMap`, which the pinned vstd does not specify (the rolling one does, so an
/// `assume_specification` here would clash there); the call sites use this forward (T9-call).
#[verifier::external_body]
#[verifier::deprecated_postcondition_mut_ref_style(false)]
pub fn btree_get_mut<'a, Key: Ord, Value>(m: &'a mut std::collections::BTreeMap<Key, Value>, k: &Key)
    -> (result: Option<&'a mut Value>)
    ensures
        vstd::laws_cmp::obeys_cmp::<Key>() ==> match result {
            Some(v) => old(m)@.contains_key(*k) && *v == old(m)@[*k] && final(m)@ == old(m)@.insert(*k, *final(v)),
            None => !old(m)@.contains_key(*k) && final(m)@ == old(m)@,
        },
{
    m.get_mut(k)
}

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(H)]
pub struct ExBuildHasherDefault<H>(std::hash::BuildHasherDefault<H>);

/// `Vec::shrink_to_fit` releases spare capacity; the contents are unchanged.
pub assume_specification<T, A: core::alloc::Allocator>[ Vec::<T, A>::shrink_to_fit ](v: &mut Vec<T, A>)
    ensures v@ == old(v)@;

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExIoError(std::io::Error);

/// `Option::or`: the option itself if it is `Some`, otherwise the alternative.
pub assume_specification<T>[ Option::<T>::or ](option: Option<T>, optb: Option<T>) -> (r: Option<T>)
    ensures r == (match option { Some(x) => Some(x), None => optb });

/// `Option::or_else`: the option itself if it is `Some`, otherwise what `f` returns.
pub assume_specification<T, F: FnOnce() -> Option<T>>[ Option::<T>::or_else ](option: Option<T>, f: F) -> (r: Option<T>)
    requires option is None ==> f.requires(()),
    ensures option is Some ==> r == option, option is None ==> f.ensures((), r);

/// `ExactSizeIterator::len`: the number of items left, a function of the iterator.
pub uninterp spec fn exact_len<I: ?Sized>(i: &I) -> nat;

/// `i.len()` for an `ExactSizeIterator` (the rolling vstd declares the trait and the pinned one does not,
/// so a trait specification here would clash there); the call sites use this forward (T9-call).
#[verifier::external_body]
pub fn exact_size_len<I: ExactSizeIterator>(i: &I) -> (r: usize)
    ensures r == exact_len(i),
{
    i.len()
}

/// [K3] `NonZeroUsize::min(a, b)`: the smaller of the two (vstd specifies no `Ord` for `NonZero`); the call sites
/// use this forward (T9-call).
#[verifier::external_body]
pub fn nonzero_min(a: core::num::NonZeroUsize, b: core::num::NonZeroUsize) -> (r: core::num::NonZeroUsize)
    ensures r.get() == if a.get() <= b.get() { a.get() } else { b.get() },
{
    core::num::NonZeroUsize::min(a, b)
}

/// [K3] The items `into_iter()` of an `IntoIterator` value yields. vstd stated this function, with the axiom below, up
/// to 0.2026.12, when its new iterator specifications removed both; the port keeps them as its own (category 1a:
/// `IntoIterator` on an iterator is the identity, as vstd's `into_iter` specification states).
pub uninterp spec fn into_iter_remaining<A, T>(iter: T) -> Seq<A>;

/// [K3] Trusted (vstd's former `axiom_from_iterator_ensures`): an iterator's `into_iter()` yields what it has left.
pub broadcast proof fn axiom_from_iterator_ensures<A, I: Iterator<Item = A>>(iter: I)
    ensures #[trigger] into_iter_remaining::<A, I>(iter) == vstd::std_specs::iter::IteratorSpec::remaining(&iter),
{ admit(); }

/// [K3] Trusted (`ExactSizeIterator`'s contract): `len()` is the number of items the iterator yields.
pub proof fn axiom_exact_len<I: ExactSizeIterator>(i: I)
    ensures exact_len(&i) == crate::ports::kad::shims::std_specs::into_iter_remaining::<<I as Iterator>::Item, I>(i).len(),
{ admit(); }

/// [K3] Trusted (std's `IntoIterator for Vec`, as vstd's `into_iter` specification states): a vector yields its
/// elements in order.
pub proof fn axiom_vec_into_iter<T>(v: Vec<T>)
    ensures crate::ports::kad::shims::std_specs::into_iter_remaining::<T, Vec<T>>(v) == v@,
{ admit(); }

/// [K3] `it.collect::<Vec<_>>()`: the items the iterator yields, in order (vstd's `collect` specification is a
/// default the opaque `impl Iterator` types do not reach); the call sites use this forward (T9-call).
#[verifier::external_body]
pub fn collect_vec<I: Iterator>(it: I) -> (r: Vec<I::Item>)
    ensures vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&it)
        ==> r@ == vstd::std_specs::iter::IteratorSpec::remaining(&it),
{
    it.collect()
}

/// [K3-5] `debug_assert!(c)`: a check of debug builds; the call sites use this forward (T9-call: the macro's panic
/// path is not in the verified language). Release builds do not evaluate it; the port evaluates `c` either way, and
/// the conditions it is used with have no side effect.
#[verifier::external_body]
pub fn debug_assert_k3(c: bool) {
    debug_assert!(c);
}

/// [K3-5] `v.iter()` collected: the references a loop over `v` visits, in order (`discovered`'s argument); the call
/// sites use this forward (T9-call).
#[verifier::external_body]
pub fn refs_k3<T>(v: &Vec<T>) -> (r: Vec<&T>)
    ensures r@.len() == v@.len(), forall|i: int| 0 <= i < v@.len() ==> *(#[trigger] r@[i]) == v@[i],
{
    v.iter().collect()
}

/// [K3-5] `a.iter().chain(b.iter())` collected; the call sites use this forward (T9-call).
#[verifier::external_body]
pub fn refs_chain_k3<'a, T>(a: &'a Vec<T>, b: &'a Vec<T>) -> (r: Vec<&'a T>)
    ensures
        r@.len() == a@.len() + b@.len(),
        forall|i: int| 0 <= i < a@.len() ==> *(#[trigger] r@[i]) == a@[i],
        forall|i: int| 0 <= i < b@.len() ==> *(#[trigger] r@[a@.len() + i]) == b@[i],
{
    a.iter().chain(b.iter()).collect()
}

/// [K3-5] `peer.multiaddrs.iter().cloned().collect()` into a query's address list; the call sites use this forward
/// (T9-call). Not specified: the addresses a query collects are no part of the spec's view.
#[verifier::external_body]
pub fn addrs_collect_k3(v: &Vec<crate::ports::kad::shims::libp2p_core::Multiaddr>)
    -> crate::ports::kad::shims::smallvec::SmallVec<[crate::ports::kad::shims::libp2p_core::Multiaddr; 8]>
{
    v.iter().cloned().collect()
}

/// [K3-5] `m.insert(k, v);` on a query's address map (the old value dropped); the call sites use this forward (T9-call).
/// Not specified, as `addrs_collect_k3`.
#[verifier::external_body]
pub fn addrs_insert_k3(m: &mut crate::ports::kad::shims::fnv::FnvHashMap<crate::ports::kad::shims::libp2p_identity::PeerId,
    crate::ports::kad::shims::smallvec::SmallVec<[crate::ports::kad::shims::libp2p_core::Multiaddr; 8]>>,
    k: crate::ports::kad::shims::libp2p_identity::PeerId,
    v: crate::ports::kad::shims::smallvec::SmallVec<[crate::ports::kad::shims::libp2p_core::Multiaddr; 8]>)
{
    m.insert(k, v);
}

/// [K3-5] `m.insert(k, v)`, `m.len()`, `m.pop_last()` on a `BTreeMap` (a GET query's caching candidates); the call
/// sites use these forwards (T9-call). Not specified: the candidates are no part of the spec's view.
#[verifier::external_body]
pub fn btree_insert_k3<K: Ord, V>(m: &mut std::collections::BTreeMap<K, V>, k: K, v: V) -> Option<V> {
    m.insert(k, v)
}
#[verifier::external_body]
pub fn btree_len_k3<K, V>(m: &std::collections::BTreeMap<K, V>) -> usize {
    m.len()
}
#[verifier::external_body]
pub fn btree_pop_last_k3<K: Ord, V>(m: &mut std::collections::BTreeMap<K, V>) -> Option<(K, V)> {
    m.pop_last()
}

/// [K3-5] `provider_peers.iter().map(|p| p.node_id).collect()` into a `HashSet`; the call sites use this forward
/// (T9-call). [K3-10] Specified: the set is the peers' identities (the application event's providers are bound to the
/// spec's output through it).
#[verifier::external_body]
pub fn node_ids_k3(v: &Vec<crate::ports::kad::protocol::KadPeer>)
    -> (r: std::collections::HashSet<crate::ports::kad::shims::libp2p_identity::PeerId>)
    ensures r@ == v@.map_values(|p: crate::ports::kad::protocol::KadPeer| p.node_id).to_set(),
{
    v.iter().map(|p| p.node_id).collect()
}

/// [K3] The keys of a `HashMap`, collected in the map's iteration order (the order `iter_mut` visits them; a loop
/// over these keys with `get_mut` visits the same entries in the same order). The call sites use this forward
/// (T3: an `iter_mut` loop over the map becomes a loop over its keys).
#[verifier::external_body]
pub fn hash_keys<K: Copy + Eq + std::hash::Hash, V, S: std::hash::BuildHasher>(m: &std::collections::HashMap<K, V, S>) -> (out: Vec<K>)
    ensures out@.to_set() == m@.dom(), out@.no_duplicates(),
{
    m.keys().copied().collect()
}

/// [K3] `c.into_owned()` for a `Cow<PeerId>`: the peer it stands for; the call sites use this forward (T9-call; the
/// generic `Cow` specifications stay signature-level, see `cow_rec`).
#[verifier::external_body]
pub fn cow_peer_owned<'a>(c: std::borrow::Cow<'a, crate::ports::kad::shims::libp2p_identity::PeerId>)
    -> (r: crate::ports::kad::shims::libp2p_identity::PeerId)
    ensures r == (match c { std::borrow::Cow::Borrowed(x) => *x, std::borrow::Cow::Owned(x) => x }),
{
    c.into_owned()
}

/// [K3] `q.is_empty()` on a `VecDeque` (vstd does not specify it; a global `assume_specification` is avoided, see
/// `cow_rec`); the call sites use this forward (T9-call).
#[verifier::external_body]
pub fn vec_deque_is_empty<T>(q: &std::collections::VecDeque<T>) -> (r: bool)
    ensures r == (q@.len() == 0),
{
    q.is_empty()
}

/// [K3] `cx.waker().clone()`: the task's waker; the call sites use this forward (T9-call).
#[verifier::external_body]
pub fn waker_k3(cx: &std::task::Context<'_>) -> std::task::Waker {
    cx.waker().clone()
}

/// `x.checked_shr(rhs)` on a `u64`: `None` exactly when the shift is 64 or more; a right shift never grows the value.
/// vstd specifies `checked_shr` from 0.2026.12.20 on and not before (verus-lang/verus#3785), so an
/// `assume_specification` here would clash there; the call site uses this forward (T9-call).
#[verifier::external_body]
pub fn checked_shr_u64(x: u64, rhs: u32) -> (r: Option<u64>)
    ensures r is Some <==> rhs < 64, r matches Some(v) ==> v <= x,
{
    x.checked_shr(rhs)
}

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExWaker(std::task::Waker);

// `std::task::Context` (opaque) and `std::task::Poll`: vstd specifies both types since 0.2026.12.

/// [K2] `AsRef`, declared to the verifier: the k-buckets bound their keys by `AsRef<KeyBytes>`. No contract (an
/// implementation states its own). Verus 0.2026.12 rejects a bound on a trait it has not been told of (a warning
/// before); the crate declares the trait once, here.
#[verifier::external_trait_specification]
pub trait ExAsRef<T: core::marker::PointeeSized>: core::marker::PointeeSized {
    type ExternalTraitSpecificationFor: core::convert::AsRef<T>;

    fn as_ref(&self) -> &T;
}

/// [A17] A counter's `+= 1` that aborts instead of wrapping. KG17 / KG19 / KG35 (a query's progress step, provider
/// count and statistics, the query identifiers, the bootstrap counters) were universal axioms
/// (`axiom_step_bounded(s) ensures s.count < usize::MAX` for every `s`), which are false as stated; the honest
/// encoding is this: the port aborts where upstream would wrap (the ledger's T-A17), and no assumption is left.
#[verifier::external_body]
pub fn checked_inc_usize(n: usize) -> (r: usize)
    ensures r == n + 1,
{ n.checked_add(1).expect("counter overflow (KG17/KG19/KG35: upstream wraps here)") }

/// [A17] `a += b` for a provider count, aborting instead of wrapping (KG17).
#[verifier::external_body]
pub fn checked_add_usize(a: usize, b: usize) -> (r: usize)
    ensures r == a + b,
{ a.checked_add(b).expect("counter overflow (KG17: upstream wraps here)") }

/// [A17] A `u32` statistic's `+= 1`, aborting instead of wrapping (KG17).
#[verifier::external_body]
pub fn checked_inc_u32(n: u32) -> (r: u32)
    ensures r == n + 1,
{ n.checked_add(1).expect("counter overflow (KG17: upstream wraps here)") }

/// A panic inside the verified region is a proof failure: every call site must be unreachable
/// (the raft-rs port's `abort`; `-> !` as vstd's `__call_panic`).
#[verifier::external_body]
pub fn abort(msg: &str) -> !
    requires false,
{
    std::panic!("{}", msg)
}

} // verus!
