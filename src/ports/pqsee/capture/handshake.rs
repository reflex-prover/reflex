//! Framing of one TLS Handshake message (RFC 8446 §4).
//!
//! From the crate root, run `verus --crate-type lib src/capture/handshake.rs`
//! with Verus 0.2026.12.06.d8ac11a and Rust 1.100.1. Cargo builds the same
//! functions without the specifications. The proofs cover the four-byte
//! header and message boundary only. Callers handle buffering and body parsing.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn frame_size(bytes: Seq<u8>) -> int
        recommends bytes.len() >= 4
    {
        4 + bytes[1] as int * 65536 + bytes[2] as int * 256 + bytes[3] as int
    }
}

/// Decode the declared size, including the header, before the body arrives.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures
        match result {
            None => bytes.len() < 4,
            Some(size) => bytes.len() >= 4 && 4 <= size <= 0x1000003
                && size == frame_size(bytes@),
        },
))]
pub fn declared_size(bytes: &[u8]) -> Option<usize> {
    if bytes.len() < 4 {
        return None;
    }
    let length = (bytes[1] as usize * 256 + bytes[2] as usize) * 256 + bytes[3] as usize;
    Some(4 + length)
}

/// Return the type and exclusive end of the first complete message.
/// A partial header or body needs more data. Leave any trailing bytes for the next call.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures
        match result {
            None => bytes.len() < 4 || frame_size(bytes@) > bytes.len(),
            Some((kind, end)) => 4 <= end <= bytes.len()
                && kind == bytes@[0]
                && end == frame_size(bytes@),
        },
))]
pub fn first_message(bytes: &[u8]) -> Option<(u8, usize)> {
    let Some(end) = declared_size(bytes) else {
        return None;
    };
    if end > bytes.len() {
        return None;
    }
    Some((bytes[0], end))
}

#[cfg(verus_keep_ghost)]
verus! {
    /// Offset just past the last complete message in `bytes`, continuing
    /// from `at`: a partial header or body stops the scan, and the rest
    /// is left for the next buffer.
    pub open spec fn scan_from(bytes: Seq<u8>, at: int) -> int
        recommends at >= 0 && at <= bytes.len()
        decreases bytes.len() - at,
    {
        if at + 4 > bytes.len() {
            at
        } else {
            let end: int = at + frame_size(bytes.subrange(at, bytes.len() as int));
            if end > bytes.len() {
                at
            } else {
                scan_from(bytes, end)
            }
        }
    }
}

/// The number of leading bytes of `bytes` that form whole handshake
/// messages: the drain point for a buffered stream whose callers have
/// processed each whole message in order.
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures ret as int == scan_from(bytes@, 0) && ret <= bytes.len(),
))]
pub fn consumed(bytes: &[u8]) -> usize {
    let mut at = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant at <= bytes.len() && scan_from(bytes@, at as int) == scan_from(bytes@, 0),
        decreases bytes.len() - at,
    ))]
    while bytes.len() - at >= 4 {
        let size = 4
            + bytes[at + 1] as usize * 65536
            + bytes[at + 2] as usize * 256
            + bytes[at + 3] as usize;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(size as int == frame_size(bytes@.subrange(at as int, bytes.len() as int)));
        }
        if size > bytes.len() - at {
            return at;
        }
        at += size;
    }
    at
}

#[cfg(test)]
mod tests {
    use super::{consumed, declared_size, first_message};

    #[test]
    fn header_does_not_require_the_body() {
        assert_eq!(declared_size(&[1, 255, 255]), None);
        assert_eq!(declared_size(&[1, 255, 255, 255]), Some(4 + 0xffffff));
    }

    #[test]
    fn fragmented_and_coalesced_messages() {
        let bytes = [1, 0, 0, 2, 0xaa, 0xbb, 14, 0, 0, 0];
        for split in 0..6 {
            assert_eq!(first_message(&bytes[..split]), None);
        }
        for split in 6..=bytes.len() {
            assert_eq!(first_message(&bytes[..split]), Some((1, 6)));
        }
        assert_eq!(first_message(&bytes[6..]), Some((14, 4)));
    }

    #[test]
    fn big_endian_length_uses_all_three_bytes() {
        let mut bytes = vec![0; 4 + 0x010203];
        bytes[..4].copy_from_slice(&[2, 1, 2, 3]);
        assert_eq!(first_message(&bytes), Some((2, bytes.len())));
        bytes.pop();
        assert_eq!(first_message(&bytes), None);
        assert_eq!(first_message(&[1, 255, 255, 255]), None);
    }

    #[test]
    fn consumed_counts_whole_messages() {
        let bytes = [1, 0, 0, 2, 0xaa, 0xbb, 14, 0, 0, 0, 1, 0, 0, 5, 9];
        assert_eq!(consumed(&bytes), 10);
        assert_eq!(consumed(&bytes[..6]), 6);
        assert_eq!(consumed(&bytes[..5]), 0);
        assert_eq!(consumed(&[]), 0);
        assert_eq!(consumed(&bytes[6..10]), 4);
        // Every prefix drains at a message boundary or zero.
        for split in 0..=bytes.len() {
            let drained = consumed(&bytes[..split]);
            assert!(
                drained == 0 || drained == 6 || drained == 10,
                "split {split}"
            );
        }
    }
}
