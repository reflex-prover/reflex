//! [port, Q2, own] Specifications of what the verified core calls outside itself: the codec's `VarInt` (trusted
//! support, carried verbatim in `varint.rs`) and the std operations vstd does not specify (T7). Each is stated once
//! for the crate.
use std::collections::VecDeque;

use vstd::prelude::*;

use crate::ports::quinn::{StreamId, TransportError, VarInt, VarIntBoundsExceeded};
use crate::ports::quinn::frame::{FrameType, ResetStream, StopSending, StreamMeta};

verus! {

// ---- `VarInt` (varint.rs): an integer below 2^62

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExVarInt(VarInt);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExVarIntBoundsExceeded(VarIntBoundsExceeded);

/// The integer a `VarInt` holds.
pub uninterp spec fn vi(v: VarInt) -> u64;

pub open spec fn varint_bound() -> u64 {
    0x4000_0000_0000_0000u64
}

/// `VarInt::from_u64`: succeeds iff `x < 2^62` (varint.rs).
pub assume_specification[ VarInt::from_u64 ](x: u64) -> (r: Result<VarInt, VarIntBoundsExceeded>)
    ensures
        x < varint_bound() ==> (r matches Ok(v) && vi(v) == x),
        x >= varint_bound() ==> r is Err;

/// `VarInt::from_u64_unchecked` (unsafe: the caller ensures `x < 2^62`).
pub assume_specification[ VarInt::from_u64_unchecked ](x: u64) -> (r: VarInt)
    requires x < varint_bound(),
    ensures vi(r) == x;

/// `VarInt::into_inner`.
pub assume_specification[ VarInt::into_inner ](v: VarInt) -> (r: u64)
    ensures r == vi(v);

/// `VarInt::size`: the length of the encoding, 1 to 8 bytes; it panics on a value of 2^62 or more, which no
/// `VarInt` holds.
pub assume_specification[ VarInt::size ](v: VarInt) -> (r: usize)
    ensures 1 <= r <= 8;

/// `u64::from(VarInt)`.
pub assume_specification[ <u64 as From<VarInt>>::from ](v: VarInt) -> (r: u64)
    ensures r == vi(v);

/// [port, Q3] `VarInt`'s derived order (`#[derive(PartialOrd)]` on its one `u64` field) compares the integers it
/// holds (trusted, as the other `VarInt` specifications; it gives `<`, `>` and the rest their meaning).
#[verifier::assume_external_impl]
impl vstd::std_specs::cmp::PartialOrdSpecImpl for VarInt {
    open spec fn obeys_partial_cmp_spec() -> bool { true }
    open spec fn partial_cmp_spec(&self, other: &VarInt) -> Option<core::cmp::Ordering> {
        Some(if vi(*self) < vi(*other) { core::cmp::Ordering::Less } else if vi(*self) == vi(*other) {
            core::cmp::Ordering::Equal } else { core::cmp::Ordering::Greater })
    }
}

// ---- the frames the core reads (frame.rs)

#[verifier::external_type_specification]
pub struct ExStreamMeta(crate::ports::quinn::frame::StreamMeta);

#[verifier::external_type_specification]
pub struct ExStream(crate::ports::quinn::frame::Stream);

#[verifier::external_type_specification]
pub struct ExStopSending(crate::ports::quinn::frame::StopSending);

/// `VarInt::from(u32)` (varint.rs).
pub assume_specification[ <VarInt as From<u32>>::from ](x: u32) -> (r: VarInt)
    ensures vi(r) == x as u64;

/// `StreamId` (a `u64` with derived `Eq` and `Hash`) obeys the hash-table key model, and std's default hasher builds
/// valid hashers (the shim's `FxHashMap` is std's `HashMap`).
pub broadcast proof fn axiom_stream_id_key_model()
    ensures
        #[trigger] vstd::std_specs::hash::obeys_key_model::<crate::ports::quinn::StreamId>(),
{
    admit();
}

/// `StreamId`'s derived `==` is equality of values. Verus 0.2026.12 states the hash-table operations through
/// `eq_spec`, so the key model's "`==` is by content" now has to be said for `eq_spec` too: the same trust as
/// `axiom_stream_id_key_model`, spelled for the new vstd.
pub broadcast proof fn axiom_stream_id_concrete_eq()
    ensures
        #[trigger] vstd::laws_eq::obeys_concrete_eq::<crate::ports::quinn::StreamId>(),
{
    admit();
}

// ---- the transport error (transport_error.rs): its constructors, by RFC 9000 error code (§20.1)

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExTransportError(TransportError);

/// The error code a `TransportError` carries.
pub uninterp spec fn te_code(e: TransportError) -> u64;

pub assume_specification<T: Into<String>>[ TransportError::INTERNAL_ERROR::<T> ](reason: T) -> (r: TransportError)
    ensures te_code(r) == 0x1;

pub assume_specification<T: Into<String>>[ TransportError::FLOW_CONTROL_ERROR::<T> ](reason: T) -> (r: TransportError)
    ensures te_code(r) == 0x3;

pub assume_specification<T: Into<String>>[ TransportError::STREAM_LIMIT_ERROR::<T> ](reason: T) -> (r: TransportError)
    ensures te_code(r) == 0x4;

pub assume_specification<T: Into<String>>[ TransportError::STREAM_STATE_ERROR::<T> ](reason: T) -> (r: TransportError)
    ensures te_code(r) == 0x5;

pub assume_specification<T: Into<String>>[ TransportError::FINAL_SIZE_ERROR::<T> ](reason: T) -> (r: TransportError)
    ensures te_code(r) == 0x6;

pub assume_specification<T: Into<String>>[ TransportError::FRAME_ENCODING_ERROR::<T> ](reason: T) -> (r: TransportError)
    ensures te_code(r) == 0x7;

// ---- the codec (coding.rs, frame.rs: trusted support) as the frame writers call it

/// `BufMut` (the `bytes` shim): appending bytes never fails. [port, Q3] It appends `src` to the bytes the buffer
/// holds (`bytes()`; a `Vec<u8>`'s are its view).
#[verifier::external_trait_specification]
#[verifier::external_trait_extension(BufMutSpec via BufMutSpecImpl)]
pub trait ExBufMut {
    type ExternalTraitSpecificationFor: crate::ports::quinn::shims::bytes::BufMut;

    spec fn bytes(&self) -> Seq<u8>;

    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    fn put_slice(&mut self, src: &[u8])
        ensures final(self).bytes() == old(self).bytes() + src@;
}

#[verifier::assume_external_impl]
impl BufMutSpecImpl for Vec<u8> { open spec fn bytes(&self) -> Seq<u8> { self@ } }

/// [port, Q3] The codec's encodings (trusted support, as its preconditions): a value's, a `VarInt`'s (the QUIC
/// variable-length integer), and the frame encoders'.
pub uninterp spec fn codec_enc<T>(x: T) -> Seq<u8>;
pub uninterp spec fn var_enc(x: u64) -> Seq<u8>;
pub uninterp spec fn meta_enc(m: StreamMeta, length: bool) -> Seq<u8>;
pub uninterp spec fn reset_enc(f: ResetStream) -> Seq<u8>;
pub uninterp spec fn stop_enc(f: StopSending) -> Seq<u8>;

/// [port, Q3] The frames' fields, for specifications outside this module (the types are external).
pub(crate) open spec fn stop_id(f: StopSending) -> StreamId { f.id }
pub(crate) open spec fn meta_id(m: StreamMeta) -> StreamId { m.id }
pub(crate) open spec fn meta_start(m: StreamMeta) -> u64 { m.offsets.start }
pub(crate) open spec fn meta_end(m: StreamMeta) -> u64 { m.offsets.end }
pub(crate) open spec fn meta_fin(m: StreamMeta) -> bool { m.fin }

/// `Codec`: a value encodes if it is representable (a `StreamId` must be a `VarInt`; the encoders of the others
/// accept anything they hold).
#[verifier::external_trait_specification]
#[verifier::external_trait_extension(CodecSpec via CodecSpecImpl)]
pub trait ExCodec: Sized {
    type ExternalTraitSpecificationFor: crate::ports::quinn::coding::Codec;

    spec fn encodable(&self) -> bool;

    /// [port, Q3] the value's encoding
    spec fn enc(&self) -> Seq<u8>;

    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    fn encode<B: crate::ports::quinn::shims::bytes::BufMut>(&self, buf: &mut B)
        requires self.encodable(),
        ensures final(buf).bytes() == old(buf).bytes() + self.enc();
}

/// `BufMutExt`: `write_var` unwraps `VarInt::from_u64`, so its value must be below 2^62.
#[verifier::external_trait_specification]
pub trait ExBufMutExt {
    type ExternalTraitSpecificationFor: crate::ports::quinn::coding::BufMutExt;

    fn write<T: crate::ports::quinn::coding::Codec>(&mut self, x: T)
        requires x.encodable();

    fn write_var(&mut self, x: u64)
        requires x < varint_bound();
}

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExCode(crate::ports::quinn::transport_error::Code);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExIpv4Addr(std::net::Ipv4Addr);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExIpv6Addr(std::net::Ipv6Addr);

#[verifier::assume_external_impl]
impl CodecSpecImpl for u8 { open spec fn encodable(&self) -> bool { true } open spec fn enc(&self) -> Seq<u8> { codec_enc(*self) } }
#[verifier::assume_external_impl]
impl CodecSpecImpl for u16 { open spec fn encodable(&self) -> bool { true } open spec fn enc(&self) -> Seq<u8> { codec_enc(*self) } }
#[verifier::assume_external_impl]
impl CodecSpecImpl for u32 { open spec fn encodable(&self) -> bool { true } open spec fn enc(&self) -> Seq<u8> { codec_enc(*self) } }
#[verifier::assume_external_impl]
impl CodecSpecImpl for u64 { open spec fn encodable(&self) -> bool { true } open spec fn enc(&self) -> Seq<u8> { codec_enc(*self) } }
#[verifier::assume_external_impl]
impl CodecSpecImpl for std::net::Ipv4Addr {
    open spec fn encodable(&self) -> bool { true } open spec fn enc(&self) -> Seq<u8> { codec_enc(*self) } }
#[verifier::assume_external_impl]
impl CodecSpecImpl for std::net::Ipv6Addr {
    open spec fn encodable(&self) -> bool { true } open spec fn enc(&self) -> Seq<u8> { codec_enc(*self) } }
#[verifier::assume_external_impl]
impl CodecSpecImpl for VarInt { open spec fn encodable(&self) -> bool { true } open spec fn enc(&self) -> Seq<u8> { var_enc(vi(*self)) } }
/// A frame type encodes as the `VarInt` of its number (frame.rs: `write_var(self.0)`).
#[verifier::assume_external_impl]
impl CodecSpecImpl for FrameType {
    open spec fn encodable(&self) -> bool { true }
    open spec fn enc(&self) -> Seq<u8> { var_enc(crate::ports::quinn::frame::ft_val(*self)) }
}
/// A stream id encodes as the `VarInt` of its value.
#[verifier::assume_external_impl]
impl CodecSpecImpl for StreamId {
    open spec fn encodable(&self) -> bool { self.spec_value() < varint_bound() }
    open spec fn enc(&self) -> Seq<u8> { var_enc(self.spec_value()) }
}
/// Error codes (`write_var` of the code): not written by the core.
#[verifier::assume_external_impl]
impl CodecSpecImpl for crate::ports::quinn::transport_error::Code {
    uninterp spec fn encodable(&self) -> bool;
    uninterp spec fn enc(&self) -> Seq<u8>;
}

/// The frame encoders (frame.rs): the id is a `VarInt`, and a STREAM frame's offsets are ordered `VarInt`s.
#[verifier::deprecated_postcondition_mut_ref_style(false)]
pub assume_specification<W: crate::ports::quinn::shims::bytes::BufMut>[ StreamMeta::encode::<W> ](
    m: &StreamMeta, length: bool, out: &mut W)
    requires m.id.spec_value() < varint_bound(), m.offsets.start <= m.offsets.end, m.offsets.end < varint_bound(),
    ensures final(out).bytes() == old(out).bytes() + meta_enc(*m, length); // [port, Q3]

#[verifier::deprecated_postcondition_mut_ref_style(false)]
pub assume_specification<W: crate::ports::quinn::shims::bytes::BufMut>[ ResetStream::encode::<W> ](
    f: &ResetStream, out: &mut W)
    requires f.spec_id().spec_value() < varint_bound(),
    ensures final(out).bytes() == old(out).bytes() + reset_enc(*f), // [port, Q3]
        final(out).bytes().subrange(old(out).bytes().len() as int, final(out).bytes().len() as int) == reset_enc(*f);

#[verifier::deprecated_postcondition_mut_ref_style(false)]
pub assume_specification<W: crate::ports::quinn::shims::bytes::BufMut>[ StopSending::encode::<W> ](
    f: &StopSending, out: &mut W)
    requires f.id.spec_value() < varint_bound(),
    ensures final(out).bytes() == old(out).bytes() + stop_enc(*f); // [port, Q3]

/// [port, Q3] `BufMutExt`'s blanket implementation (coding.rs): `write` appends the value's encoding, `write_var`
/// its `VarInt`'s.
#[verifier::deprecated_postcondition_mut_ref_style(false)]
pub assume_specification<B: crate::ports::quinn::shims::bytes::BufMut, T: crate::ports::quinn::coding::Codec>[
    <B as crate::ports::quinn::coding::BufMutExt>::write::<T> ](b: &mut B, x: T)
    ensures final(b).bytes() == old(b).bytes() + x.enc();

#[verifier::deprecated_postcondition_mut_ref_style(false)]
pub assume_specification<B: crate::ports::quinn::shims::bytes::BufMut>[
    <B as crate::ports::quinn::coding::BufMutExt>::write_var ](b: &mut B, x: u64)
    ensures final(b).bytes() == old(b).bytes() + var_enc(x);

/// `VarInt::try_from(u64)` (varint.rs: `from_u64`).
pub assume_specification[ <VarInt as TryFrom<u64>>::try_from ](x: u64) -> (r: Result<VarInt, VarIntBoundsExceeded>)
    ensures
        x < varint_bound() ==> (r matches Ok(v) && vi(v) == x),
        x >= varint_bound() ==> r is Err;

/// `VarInt::from(StreamId)` (lib.rs: `from_u64_unchecked` of the id's value). A trait method's implementation cannot
/// state a precondition, so the id's being a `VarInt` is asserted at each call site in the core.
pub assume_specification[ <VarInt as From<StreamId>>::from ](x: StreamId) -> (r: VarInt)
    ensures x.spec_value() < varint_bound() ==> vi(r) == x.spec_value();

/// `Range::clone` (vstd does not specify it): the ends are cloned.
pub assume_specification<Idx: Clone>[ <std::ops::Range<Idx> as Clone>::clone ](r: &std::ops::Range<Idx>)
    -> (res: std::ops::Range<Idx>)
    ensures cloned::<Idx>(r.start, res.start), cloned::<Idx>(r.end, res.end);

/// The first element of a sequence of references is in the set of its referents (proved; for `HashSet::iter().next()`,
/// whose iterator cannot be named in a proof).
pub broadcast proof fn lemma_unref_head_in_set<K>(s: Seq<&K>)
    ensures #![trigger s.unref().to_set(), s[0]] s.len() > 0 ==> s.unref().to_set().contains(*s[0]),
{
    if s.len() > 0 {
        s.unref().to_set_ensures();
        assert(s.unref()[0] == *s[0]);
    }
}

/// [1a] A byte buffer holds at most `isize::MAX` bytes (Rust's allocation limit).
pub broadcast proof fn axiom_byte_vec_len(v: &Vec<u8>)
    ensures #[trigger] v@.len() <= isize::MAX,
{
    admit();
}

// ---- std collections and combinators (T7)

// `HashMap::get_mut` is specified crate-wide in `ports::raftrs::shims` (with `key_of`/`axiom_key_of`).

/// `Option::flatten`.
pub assume_specification<T>[ Option::<Option<T>>::flatten ](o: Option<Option<T>>) -> (r: Option<T>)
    ensures r == (match o { Some(x) => x, None => None });

// `Result::inspect_err` (calls `f` on the error, returns the result unchanged): vstd states it since 0.2026.12, with the
// same contract, so the port's own specification is gone.

/// Overwriting a key a map already holds leaves its domain (proved).
pub broadcast proof fn lemma_insert_existing_dom<K, V>(m: Map<K, V>, k: K, v: V)
    requires m.contains_key(k),
    ensures #[trigger] m.insert(k, v).dom() == m.dom(),
{
    assert(m.insert(k, v).dom() =~= m.dom());
}

/// `Option::get_or_insert_with`: the value held, or the closure's (vstd does not specify it).
#[verifier::deprecated_postcondition_mut_ref_style(false)]
pub assume_specification<T, F: FnOnce() -> T>[ Option::<T>::get_or_insert_with ](o: &mut Option<T>, f: F) -> (r: &mut T)
    requires *old(o) is None ==> f.requires(()),
    ensures
        *old(o) matches Some(v) ==> *r == v,
        *old(o) is None ==> f.ensures((), *r),
        *final(o) == Some(*final(r)),
;

/// `Option::filter`: the value when the predicate holds of it (vstd does not specify it).
pub assume_specification<T, P: FnOnce(&T) -> bool>[ Option::<T>::filter ](o: Option<T>, p: P) -> (r: Option<T>)
    requires o matches Some(x) ==> p.requires((&x,)),
    ensures
        r matches Some(x) ==> o == r && p.ensures((&x,), true),
        r is None ==> (o matches Some(x) ==> p.ensures((&x,), false)),
;

// ---- sums over maps (proved; every vstd `Set` is finite)

/// The sum of `f` over a map's values.
pub open spec fn map_sum<K, V>(m: Map<K, V>, f: spec_fn(V) -> nat) -> nat
    decreases m.dom().len(),
{
    if m.dom().len() == 0 {
        0
    } else {
        let k = m.dom().choose();
        f(m[k]) + map_sum(m.remove(k), f)
    }
}

pub proof fn lemma_map_sum_remove<K, V>(m: Map<K, V>, f: spec_fn(V) -> nat, k: K)
    requires m.contains_key(k),
    ensures map_sum(m, f) == f(m[k]) + map_sum(m.remove(k), f),
    decreases m.dom().len(),
{
    assert(m.dom().len() > 0) by { assert(m.dom().contains(k)); }
    let j = m.dom().choose();
    if j != k {
        assert(m.remove(j).contains_key(k));
        lemma_map_sum_remove(m.remove(j), f, k);
        assert(m.remove(k).contains_key(j));
        lemma_map_sum_remove(m.remove(k), f, j);
        assert(m.remove(j).remove(k) =~= m.remove(k).remove(j));
    }
}

/// A map whose every value contributes nothing sums to 0.
pub proof fn lemma_map_sum_zero<K, V>(m: Map<K, V>, f: spec_fn(V) -> nat)
    requires forall|k: K| #[trigger] m.contains_key(k) ==> f(m[k]) == 0,
    ensures map_sum(m, f) == 0,
    decreases m.dom().len(),
{
    if m.dom().len() > 0 {
        let k = m.dom().choose();
        assert(m.contains_key(k));
        assert forall|j: K| #[trigger] m.remove(k).contains_key(j) implies f(m.remove(k)[j]) == 0 by {
            assert(m.contains_key(j));
        }
        lemma_map_sum_zero(m.remove(k), f);
    }
}

/// Inserting (or overwriting) one entry.
pub proof fn lemma_map_sum_insert<K, V>(m: Map<K, V>, f: spec_fn(V) -> nat, k: K, v: V)
    ensures
        map_sum(m.insert(k, v), f) + (if m.contains_key(k) { f(m[k]) } else { 0 }) == map_sum(m, f) + f(v),
{
    lemma_map_sum_remove(m.insert(k, v), f, k);
    assert(m.insert(k, v).remove(k) =~= m.remove(k));
    if m.contains_key(k) {
        lemma_map_sum_remove(m, f, k);
    } else {
        assert(m.remove(k) =~= m);
    }
}

/// Writing back the value a key holds, or removing an absent key, leaves the map (proved).
pub broadcast proof fn lemma_insert_same<K, V>(m: Map<K, V>, k: K, v: V)
    requires m.contains_key(k), m[k] == v,
    ensures #[trigger] m.insert(k, v) == m,
{
    assert(m.insert(k, v) =~= m);
}

pub broadcast proof fn lemma_remove_absent<K, V>(m: Map<K, V>, k: K)
    requires !m.contains_key(k),
    ensures #[trigger] m.remove(k) == m,
{
    assert(m.remove(k) =~= m);
}

// ---- std integers (T7)

/// `u64::pow`, within range (the core uses it for the constant `2u64.pow(62)`).
pub assume_specification[ <u64>::pow ](x: u64, exp: u32) -> (r: u64)
    requires vstd::arithmetic::power::pow(x as int, exp as nat) <= u64::MAX,
    ensures r == vstd::arithmetic::power::pow(x as int, exp as nat);

/// 2^62, the `VarInt` bound, as the core writes it.
pub proof fn lemma_pow_2_62()
    ensures vstd::arithmetic::power::pow(2, 62) == varint_bound() as int,
{
    vstd::arithmetic::power2::lemma2_to64_rest();
    vstd::arithmetic::power::lemma_pow_positive(2, 62);
}

/// A `VarInt` holds a value below 2^62 (the constructors' contract).
pub broadcast proof fn axiom_varint_bound(v: VarInt)
    ensures #[trigger] vi(v) < varint_bound(),
{
    admit();
}

// ---- std's `VecDeque` (T7)

#[verifier::deprecated_postcondition_mut_ref_style(false)]
pub assume_specification<T, A: core::alloc::Allocator>[ VecDeque::<T, A>::front_mut ](d: &mut VecDeque<T, A>) -> (r: Option<&mut T>)
    ensures
        old(d)@.len() == 0 ==> r is None && final(d)@ == old(d)@,
        old(d)@.len() > 0 ==> (r matches Some(x) && *x == old(d)@[0] && final(d)@ == old(d)@.update(0, *final(x)));

pub assume_specification<T, A: core::alloc::Allocator>[ VecDeque::<T, A>::capacity ](d: &VecDeque<T, A>) -> (r: usize)
    ensures r >= d@.len();

#[verifier::deprecated_postcondition_mut_ref_style(false)]
pub assume_specification<T, A: core::alloc::Allocator>[ VecDeque::<T, A>::shrink_to_fit ](d: &mut VecDeque<T, A>)
    ensures final(d)@ == old(d)@;

// `VecDeque::front` and `cmp::max` are specified crate-wide in `ports/openraft/shims/verus_glue.rs` (one
// specification per std function is allowed): `front` is the first element, `max` the larger argument.

pub assume_specification<T, A: core::alloc::Allocator>[ VecDeque::<T, A>::is_empty ](d: &VecDeque<T, A>) -> (r: bool)
    ensures r == (d@.len() == 0);

// ---- std's integer helpers (T7): only their panics matter where the core calls them

pub assume_specification[ usize::div_ceil ](x: usize, rhs: usize) -> usize
    requires rhs > 0;

} // verus!
