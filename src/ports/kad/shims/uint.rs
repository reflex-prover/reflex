//! `uint`: `construct_uint!` for the one 256-bit type the kad crate declares, with uint's semantics
//! (little-endian `u64` limbs; `+`, `-` and `pow` panic on overflow, as uint's do).
use std::cmp::Ordering;
use std::ops::{Add, BitXor, Sub};

use vstd::prelude::*;

verus! {
/// [K2] Opaque to the verifier (a field of `kbucket::Distance`).
#[verifier::external_body]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[verifier::external_derive] // Verus 0.2026.12 checks derives on opaque types; these stay outside verification, as before
pub struct U256Impl(pub [u64; 4]);
} // verus!
impl Default for U256Impl { fn default() -> U256Impl { U256Impl([0; 4]) } }

impl U256Impl {
    pub const MAX: U256Impl = U256Impl([u64::MAX; 4]);
    pub const fn zero() -> U256Impl { U256Impl([0; 4]) }
    pub fn from_big_endian(bytes: &[u8]) -> U256Impl {
        assert!(bytes.len() <= 32);
        let mut padded = [0u8; 32];
        padded[32 - bytes.len()..].copy_from_slice(bytes);
        let mut limbs = [0u64; 4];
        for i in 0..4 {
            let mut chunk = [0u8; 8];
            chunk.copy_from_slice(&padded[(3 - i) * 8..(4 - i) * 8]);
            limbs[i] = u64::from_be_bytes(chunk);
        }
        U256Impl(limbs)
    }
    pub fn to_big_endian(&self) -> [u8; 32] {
        let mut out = [0u8; 32];
        for i in 0..4 {
            out[(3 - i) * 8..(4 - i) * 8].copy_from_slice(&self.0[i].to_be_bytes());
        }
        out
    }
    pub fn bit(&self, index: usize) -> bool {
        index < 256 && (self.0[index / 64] >> (index % 64)) & 1 == 1
    }
    pub fn leading_zeros(&self) -> u32 {
        for i in (0..4).rev() {
            if self.0[i] != 0 {
                return (3 - i as u32) * 64 + self.0[i].leading_zeros();
            }
        }
        256
    }
    pub fn is_zero(&self) -> bool { self.0 == [0; 4] }
    pub fn overflowing_add(self, other: U256Impl) -> (U256Impl, bool) {
        let mut out = [0u64; 4];
        let mut carry = false;
        for i in 0..4 {
            let (s1, c1) = self.0[i].overflowing_add(other.0[i]);
            let (s2, c2) = s1.overflowing_add(carry as u64);
            out[i] = s2;
            carry = c1 || c2;
        }
        (U256Impl(out), carry)
    }
    pub fn overflowing_sub(self, other: U256Impl) -> (U256Impl, bool) {
        let mut out = [0u64; 4];
        let mut borrow = false;
        for i in 0..4 {
            let (d1, b1) = self.0[i].overflowing_sub(other.0[i]);
            let (d2, b2) = d1.overflowing_sub(borrow as u64);
            out[i] = d2;
            borrow = b1 || b2;
        }
        (U256Impl(out), borrow)
    }
    pub fn overflowing_mul(self, other: U256Impl) -> (U256Impl, bool) {
        let mut out = [0u64; 8];
        for i in 0..4 {
            let mut carry: u128 = 0;
            for j in 0..4 {
                let cur = out[i + j] as u128 + (self.0[i] as u128) * (other.0[j] as u128) + carry;
                out[i + j] = cur as u64;
                carry = cur >> 64;
            }
            out[i + 4] = carry as u64;
        }
        let overflow = out[4..].iter().any(|x| *x != 0);
        (U256Impl([out[0], out[1], out[2], out[3]]), overflow)
    }
    pub fn checked_pow(self, exp: U256Impl) -> Option<U256Impl> {
        let mut result = U256Impl::from(1u64);
        let mut base = self;
        let mut e = exp;
        while !e.is_zero() {
            if e.bit(0) {
                let (r, o) = result.overflowing_mul(base);
                if o { return None; }
                result = r;
            }
            e = e.shr1();
            if !e.is_zero() {
                let (b, o) = base.overflowing_mul(base);
                if o { return None; }
                base = b;
            }
        }
        Some(result)
    }
    pub fn pow(self, exp: U256Impl) -> U256Impl {
        self.checked_pow(exp).expect("arithmetic operation overflow")
    }
    fn shr1(self) -> U256Impl {
        let mut out = [0u64; 4];
        for i in 0..4 {
            out[i] = self.0[i] >> 1 | if i < 3 { self.0[i + 1] << 63 } else { 0 };
        }
        U256Impl(out)
    }
}

impl Ord for U256Impl {
    fn cmp(&self, other: &U256Impl) -> Ordering {
        for i in (0..4).rev() {
            match self.0[i].cmp(&other.0[i]) { Ordering::Equal => {}, o => return o }
        }
        Ordering::Equal
    }
}
impl PartialOrd for U256Impl {
    fn partial_cmp(&self, other: &U256Impl) -> Option<Ordering> { Some(self.cmp(other)) }
}
impl std::fmt::Debug for U256Impl {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "0x{:016x}{:016x}{:016x}{:016x}", self.0[3], self.0[2], self.0[1], self.0[0])
    }
}
impl std::fmt::Display for U256Impl {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { std::fmt::Debug::fmt(self, f) }
}
macro_rules! from_unsigned { ($($t:ty),*) => { $(impl From<$t> for U256Impl {
    fn from(x: $t) -> U256Impl { U256Impl([x as u64, 0, 0, 0]) }
})* } }
from_unsigned!(u8, u16, u32, u64, usize);
impl From<i32> for U256Impl {
    fn from(x: i32) -> U256Impl { assert!(x >= 0, "Unsigned integer can't be created from negative value"); U256Impl([x as u64, 0, 0, 0]) }
}
impl<T: Into<U256Impl>> Add<T> for U256Impl {
    type Output = U256Impl;
    fn add(self, other: T) -> U256Impl {
        let (r, o) = self.overflowing_add(other.into());
        assert!(!o, "arithmetic operation overflow");
        r
    }
}
impl<T: Into<U256Impl>> Sub<T> for U256Impl {
    type Output = U256Impl;
    fn sub(self, other: T) -> U256Impl {
        let (r, o) = self.overflowing_sub(other.into());
        assert!(!o, "arithmetic operation overflow");
        r
    }
}
impl BitXor for U256Impl {
    type Output = U256Impl;
    fn bitxor(self, other: U256Impl) -> U256Impl {
        U256Impl([self.0[0] ^ other.0[0], self.0[1] ^ other.0[1], self.0[2] ^ other.0[2], self.0[3] ^ other.0[3]])
    }
}

/// `uint::construct_uint! { pub struct U256(4); }` names this module's 256-bit type.
macro_rules! __kad_construct_uint {
    ($(#[$attr:meta])* $vis:vis struct $name:ident ( 4 ) ;) => {
        $(#[$attr])* $vis type $name = $crate::ports::kad::shims::uint::U256Impl;
    };
}
pub(crate) use __kad_construct_uint as construct_uint;
