//! [N1] The port's shims: what the ported TCP socket reaches outside itself, as the smallest
//! faithful surface (roadmap §4, the host boundary).
//!
//! - `config`: the one build-time constant the assembler reads (smoltcp's generated `config.rs`,
//!   default value).
//! - `managed`: `managed::ManagedSlice` 0.8, the storage type of `RingBuffer`, with the impls the
//!   ring buffer uses.
//! - `phy`: `PacketMeta` as compiled without the `packetmeta-id` and `segmentation-offload` features
//!   (both off): an empty struct.
//! - `ip`: the IP layer's addresses, endpoints and header representation, with the methods and
//!   conversions the socket calls. Addresses are plain octet arrays (smoltcp uses `core::net`).

pub mod config {
    use vstd::prelude::*;

    verus! {

    /// smoltcp's default (`gen_config.py`: `assembler-max-segment-count` = 4).
    pub const ASSEMBLER_MAX_SEGMENT_COUNT: usize = 4;

    } // verus!
}

pub mod managed {
    use core::ops::{Deref, DerefMut};
    use vstd::prelude::*;

    verus! {

    /// `managed::ManagedSlice` (managed 0.8, with `alloc`): borrowed or owned storage. [N2] Its view
    /// is the sequence of elements; `Deref` and `DerefMut` are specified exactly (the returned slice
    /// is the storage, and what is written through it is the storage's final content).
    #[derive(Debug)]
    pub enum ManagedSlice<'a, T: 'a> {
        Borrowed(&'a mut [T]),
        Owned(Vec<T>),
    }

    impl<'a, T: 'a> View for ManagedSlice<'a, T> {
        type V = Seq<T>;
        open spec fn view(&self) -> Seq<T> {
            match self {
                ManagedSlice::Borrowed(value) => value@,
                ManagedSlice::Owned(value) => value@,
            }
        }
    }

    impl<'a, T: 'a> From<&'a mut [T]> for ManagedSlice<'a, T> {
        // [N2] no view is stated for borrowed storage at construction (the slice is moved in as a
        // mutable reference); a socket built on borrowed buffers starts from an unknown content.
        fn from(value: &'a mut [T]) -> Self {
            ManagedSlice::Borrowed(value)
        }
    }

    impl<'a, T: 'a> vstd::std_specs::convert::FromSpecImpl<&'a mut [T]> for ManagedSlice<'a, T> {
        open spec fn obeys_from_spec() -> bool { false }
        open spec fn from_spec(v: &'a mut [T]) -> ManagedSlice<'a, T> { ManagedSlice::Borrowed(v) }
    }

    impl<'a, T: 'a> From<Vec<T>> for ManagedSlice<'a, T> {
        fn from(value: Vec<T>) -> (r: Self)
            ensures r@ == value@,
        {
            ManagedSlice::Owned(value)
        }
    }

    impl<'a, T: 'a> vstd::std_specs::convert::FromSpecImpl<Vec<T>> for ManagedSlice<'a, T> {
        open spec fn obeys_from_spec() -> bool { true }
        open spec fn from_spec(v: Vec<T>) -> ManagedSlice<'a, T> { ManagedSlice::Owned(v) }
    }

    impl<'a, T: 'a> Deref for ManagedSlice<'a, T> {
        type Target = [T];
        fn deref(&self) -> (r: &[T])
            ensures r@ == self@,
        {
            match self {
                ManagedSlice::Borrowed(value) => value,
                ManagedSlice::Owned(value) => value,
            }
        }
    }

    impl<'a, T: 'a> DerefMut for ManagedSlice<'a, T> {
        #[verifier::deprecated_postcondition_mut_ref_style(false)]
        fn deref_mut(&mut self) -> (r: &mut [T])
            ensures r@ == old(self)@, final(self)@ == final(r)@,
        {
            match self {
                ManagedSlice::Borrowed(value) => value,
                ManagedSlice::Owned(value) => value,
            }
        }
    }

    } // verus!
}

pub mod phy {
    use vstd::prelude::*;

    verus! {

    /// `phy::PacketMeta` without `packetmeta-id` and `segmentation-offload`.
    #[derive(Debug, PartialEq, Eq, Hash, Clone, Copy, Default, Structural)] // [port, NT6] `Structural`: `==` is structural equality for Verus
    pub struct PacketMeta {}

    } // verus!
}

pub mod ip {
    use core::fmt;
    use vstd::prelude::*;

    verus! {

    /// [N2] The addresses as plain octets (smoltcp uses `core::net::Ipv4Addr` / `Ipv6Addr`, whose
    /// equality and accessors vstd does not specify). The socket only compares them, asks whether
    /// they are unspecified and reads their version.
    #[derive(Debug, Hash, PartialEq, Eq, PartialOrd, Ord, Clone, Copy, Structural)] // [port, NT6] `Structural`: `==` is structural equality for Verus
    pub struct Ipv4Address(pub [u8; 4]);

    #[derive(Debug, Hash, PartialEq, Eq, PartialOrd, Ord, Clone, Copy, Structural)] // [port, NT6] `Structural`: `==` is structural equality for Verus
    pub struct Ipv6Address(pub [u8; 16]);

    impl Ipv4Address {
        pub const fn new(a0: u8, a1: u8, a2: u8, a3: u8) -> Ipv4Address {
            Ipv4Address([a0, a1, a2, a3])
        }

        pub fn is_unspecified(&self) -> bool {
            self.0[0] == 0 && self.0[1] == 0 && self.0[2] == 0 && self.0[3] == 0
        }
    }

    impl Ipv6Address {
        pub fn is_unspecified(&self) -> bool {
            let mut i = 0;
            while i < 16
                invariant i <= 16,
                decreases 16 - i,
            {
                if self.0[i] != 0 {
                    return false;
                }
                i += 1;
            }
            true
        }
    }

    pub const IPV4_HEADER_LEN: usize = 20;
    pub const IPV6_HEADER_LEN: usize = 40;

    /// `wire::IpVersion`.
    #[derive(Debug, Hash, PartialEq, Eq, PartialOrd, Ord, Clone, Copy, Structural)] // [port, NT6] `Structural`: `==` is structural equality for Verus
    pub enum Version {
        Ipv4,
        Ipv6,
    }

    /// `wire::IpProtocol`, reduced to the value the socket uses.
    #[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Clone, Copy, Hash, Structural)] // [port, NT6] `Structural`: `==` is structural equality for Verus
    pub enum Protocol {
        Tcp,
    }

    /// `wire::IpAddress`.
    #[derive(Debug, Hash, PartialEq, Eq, PartialOrd, Ord, Clone, Copy, Structural)] // [port, NT6] `Structural`: `==` is structural equality for Verus
    pub enum Address {
        Ipv4(Ipv4Address),
        Ipv6(Ipv6Address),
    }

    impl Address {
        pub const fn v4(a0: u8, a1: u8, a2: u8, a3: u8) -> Address {
            Address::Ipv4(Ipv4Address::new(a0, a1, a2, a3))
        }

        pub open spec fn spec_version(&self) -> Version {
            match self { Address::Ipv4(_) => Version::Ipv4, Address::Ipv6(_) => Version::Ipv6 }
        }

        #[verifier::when_used_as_spec(spec_version)]
        pub const fn version(&self) -> (r: Version)
            ensures r == self.spec_version(),
        {
            match self {
                Address::Ipv4(_) => Version::Ipv4,
                Address::Ipv6(_) => Version::Ipv6,
            }
        }

        pub fn is_unspecified(&self) -> bool {
            match self {
                Address::Ipv4(addr) => addr.is_unspecified(),
                Address::Ipv6(addr) => addr.is_unspecified(),
            }
        }
    }

    impl From<Ipv4Address> for Address {
        fn from(addr: Ipv4Address) -> (r: Self)
            ensures r == Address::Ipv4(addr),
        {
            Address::Ipv4(addr)
        }
    }

    impl vstd::std_specs::convert::FromSpecImpl<Ipv4Address> for Address {
        open spec fn obeys_from_spec() -> bool { true }
        open spec fn from_spec(v: Ipv4Address) -> Address { Address::Ipv4(v) }
    }

    impl From<Ipv6Address> for Address {
        fn from(addr: Ipv6Address) -> (r: Self)
            ensures r == Address::Ipv6(addr),
        {
            Address::Ipv6(addr)
        }
    }

    impl vstd::std_specs::convert::FromSpecImpl<Ipv6Address> for Address {
        open spec fn obeys_from_spec() -> bool { true }
        open spec fn from_spec(v: Ipv6Address) -> Address { Address::Ipv6(v) }
    }

    /// `wire::IpEndpoint`.
    #[derive(Debug, Hash, PartialEq, Eq, PartialOrd, Ord, Clone, Copy, Structural)] // [port, NT6] `Structural`: `==` is structural equality for Verus
    pub struct Endpoint {
        pub addr: Address,
        pub port: u16,
    }

    impl Endpoint {
        pub const fn new(addr: Address, port: u16) -> (r: Endpoint)
            ensures r == (Endpoint { addr, port }),
        {
            Endpoint { addr, port }
        }
    }

    /// `wire::IpListenEndpoint`.
    #[derive(Debug, Hash, PartialEq, Eq, PartialOrd, Ord, Clone, Copy, Default, Structural)] // [port, NT6] `Structural`: `==` is structural equality for Verus
    pub struct ListenEndpoint {
        pub addr: Option<Address>,
        pub port: u16,
    }

    impl ListenEndpoint {
        pub const fn is_specified(&self) -> bool {
            self.addr.is_some() && self.port != 0
        }
    }

    impl From<u16> for ListenEndpoint {
        fn from(port: u16) -> (r: ListenEndpoint)
            ensures r == (ListenEndpoint { addr: None, port }),
        {
            ListenEndpoint { addr: None, port }
        }
    }

    impl vstd::std_specs::convert::FromSpecImpl<u16> for ListenEndpoint {
        open spec fn obeys_from_spec() -> bool { true }
        open spec fn from_spec(v: u16) -> ListenEndpoint { ListenEndpoint { addr: None, port: v } }
    }

    impl From<Endpoint> for ListenEndpoint {
        fn from(endpoint: Endpoint) -> (r: ListenEndpoint)
            ensures r == (ListenEndpoint { addr: Some(endpoint.addr), port: endpoint.port }),
        {
            ListenEndpoint { addr: Some(endpoint.addr), port: endpoint.port }
        }
    }

    impl vstd::std_specs::convert::FromSpecImpl<Endpoint> for ListenEndpoint {
        open spec fn obeys_from_spec() -> bool { true }
        open spec fn from_spec(v: Endpoint) -> ListenEndpoint { ListenEndpoint { addr: Some(v.addr), port: v.port } }
    }

    /// `wire::IpRepr`, reduced to what the socket reads and writes: the addresses, the version, the
    /// header length, the payload length and the hop limit.
    #[derive(Debug, PartialEq, Eq, Clone, Copy, Structural)] // [port, NT6] `Structural`: `==` is structural equality for Verus
    pub struct Repr {
        pub src_addr: Address,
        pub dst_addr: Address,
        pub next_header: Protocol,
        pub payload_len: usize,
        pub hop_limit: u8,
    }

    impl Repr {
        pub fn new(src_addr: Address, dst_addr: Address, next_header: Protocol, payload_len: usize,
            hop_limit: u8) -> (r: Repr)
            ensures r == (Repr { src_addr, dst_addr, next_header, payload_len, hop_limit }),
        {
            Repr { src_addr, dst_addr, next_header, payload_len, hop_limit }
        }

        pub const fn version(&self) -> (r: Version)
            ensures r == self.src_addr.version(),
        {
            self.src_addr.version()
        }

        pub const fn src_addr(&self) -> (r: Address)
            ensures r == self.src_addr,
        {
            self.src_addr
        }

        pub const fn dst_addr(&self) -> (r: Address)
            ensures r == self.dst_addr,
        {
            self.dst_addr
        }

        pub const fn header_len(&self) -> (r: usize)
            ensures r <= IPV6_HEADER_LEN,
        {
            match self.version() {
                Version::Ipv4 => IPV4_HEADER_LEN,
                Version::Ipv6 => IPV6_HEADER_LEN,
            }
        }

        pub fn set_payload_len(&mut self, length: usize)
            ensures *self == (Repr { payload_len: length, ..*old(self) }),
        {
            self.payload_len = length;
        }
    }

    } // verus!

    // Conversions with generic parameters and formatting stay outside `verus!`.
    impl<T: Into<Address>> From<(T, u16)> for Endpoint {
        fn from((addr, port): (T, u16)) -> Endpoint {
            Endpoint { addr: addr.into(), port }
        }
    }

    impl<T: Into<Address>> From<(T, u16)> for ListenEndpoint {
        fn from((addr, port): (T, u16)) -> ListenEndpoint {
            ListenEndpoint { addr: Some(addr.into()), port }
        }
    }

    impl fmt::Display for Address {
        fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
            match self {
                Address::Ipv4(a) => write!(f, "{}.{}.{}.{}", a.0[0], a.0[1], a.0[2], a.0[3]),
                Address::Ipv6(a) => write!(f, "{:?}", a.0),
            }
        }
    }

    impl fmt::Display for Endpoint {
        fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
            write!(f, "{}:{}", self.addr, self.port)
        }
    }

    impl fmt::Display for ListenEndpoint {
        fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
            if let Some(addr) = self.addr {
                write!(f, "{}:{}", addr, self.port)
            } else {
                write!(f, "*:{}", self.port)
            }
        }
    }
}

pub mod panic {
    use vstd::prelude::*;

    verus! {

    /// [N2] Every panic of the port ends here; `requires false` makes reaching it a proof failure.
    #[verifier::external_body]
    pub fn abort(msg: &str) -> !
        requires false,
    {
        // `std::` explicitly: mod.rs shadows `panic!` for the whole port.
        std::panic!("smoltcp fatal: {}", msg)
    }

    } // verus!
}

/// [N2, T7] std functions the port calls that vstd leaves unspecified, with their documented
/// meaning. The code is unchanged; only these specifications are trusted.
pub mod std_specs {
    use vstd::prelude::*;
    use vstd::std_specs::cmp::OrdSpec;

    verus! {

    pub assume_specification[ i64::unsigned_abs ](x: i64) -> (r: u64)
        ensures r == (if x >= 0 { x as int } else { -x }),
    ;

    pub assume_specification[ i32::unsigned_abs ](x: i32) -> (r: u32)
        ensures r == (if x >= 0 { x as int } else { -x }),
    ;

    /// `leading_zeros` of a `usize` (64 bits): at most 64; at least 33 for a value up to 2^30, exactly 33
    /// at 2^30 (the facts `Socket::new` / `reset` use). Verus 0.2026.12 specifies `usize::leading_zeros` itself
    /// (`usize_leading_zeros`, with its bit facts); these are proved from that, no longer assumed.
    pub broadcast proof fn lemma_usize_leading_zeros_bounds(x: usize)
        ensures
            #[trigger] vstd::std_specs::bits::usize_leading_zeros(x) <= 64,
            x <= 0x4000_0000 ==> vstd::std_specs::bits::usize_leading_zeros(x) >= 33,
            x == 0x4000_0000 ==> vstd::std_specs::bits::usize_leading_zeros(x) == 33,
    {
        vstd::std_specs::bits::axiom_usize_leading_zeros(x);
        let lz = vstd::std_specs::bits::usize_leading_zeros(x);
        if x <= 0x4000_0000 && x != 0 && lz <= 32 {
            let s: usize = (63 - lz) as usize;
            assert(x >> s == 0) by (bit_vector) requires x <= 0x4000_0000usize, 31 <= s < 64;
            assert((x >> s) & 1usize == 0usize) by (bit_vector) requires x >> s == 0usize;
        }
        if x == 0x4000_0000 && lz >= 34 {
            let s: usize = (64 - lz) as usize;
            assert(x >> s != 0) by (bit_vector) requires x == 0x4000_0000usize, s <= 30;
        }
    }

    /// `div_ceil`: the quotient rounded up.
    pub assume_specification[ u32::div_ceil ](x: u32, rhs: u32) -> (r: u32)
        requires rhs > 0,
        ensures r == (x as int + rhs - 1) / (rhs as int),
    ;

    // `Result::unwrap_or`, `cmp::min` and `cmp::max`: vstd states them since 0.2026.12 (`unwrap_or` with the same
    // contract), so the crate's own specifications are gone.

    // `Option<&T>::copied` (assembler `add`): vstd states it since 0.2026.10.18, with the same `ensures`.

    /// `[T]::fill` (assembler `clear`): every element a clone of `value`, the length kept.
    pub assume_specification<T: Clone>[ <[T]>::fill ](s: &mut [T], value: T)
        ensures s@.len() == old(s)@.len(),
            forall|i: int| 0 <= i < old(s)@.len() ==> cloned(value, #[trigger] s@[i]),
    ;


    } // verus!
}
