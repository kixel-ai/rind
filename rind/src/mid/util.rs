// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// The portable backend swaps out the curves that use some of these.
#![cfg_attr(
    rind_backend = "portable",
    allow(
        dead_code,
        reason = "the portable backend runs other code for some curves"
    )
)]

use crate::Error;

/// The total length of `parts`, in bytes, failing with [`Error::WrongLength`]
/// if it overflows, as it can when they overlap.
pub(crate) fn total_len(parts: &[&[u8]]) -> Result<usize, Error> {
    total_len_from(parts, 0, parts.len(), 0)
}

/// `total` and the lengths of the `n` parts from `i` on.
///
/// It recurses, since Aeneas translates no loop with a slice of borrows in
/// scope, and halves `n` each time, so that no number of parts overflows the
/// stack.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i + n <= parts.len()"
)]
fn total_len_from(parts: &[&[u8]], i: usize, n: usize, total: usize) -> Result<usize, Error> {
    if n > 1 {
        let half = n / 2;
        match total_len_from(parts, i, half, total) {
            Ok(total) => total_len_from(parts, i + half, n - half, total),
            Err(e) => Err(e),
        }
    } else if n == 1 {
        match total.checked_add(parts[i].len()) {
            Some(total) => Ok(total),
            None => Err(Error::WrongLength),
        }
    } else {
        Ok(total)
    }
}

/// The concatenation of `parts`, if at most one part holds it, so that
/// nothing need join them.
#[inline]
#[expect(clippy::indexing_slicing, reason = "parts.len() is 1")]
pub(crate) fn sole_part<'a>(parts: &[&'a [u8]]) -> Option<&'a [u8]> {
    match parts.len() {
        0 => Some(&[]),
        1 => Some(parts[0]),
        _ => None,
    }
}

macro_rules! little_endian {
    ([u64; $N:literal], $fn_array_to:ident, $fn_slice_to:ident, $fn_to_bytes:ident) => {
        #[expect(clippy::indexing_slicing, reason = "ir < N, the length of r")]
        #[allow(
            clippy::allow_attributes,
            clippy::unwrap_used,
            reason = "b is 8 bytes; Clippy does not see the unwrap in a macro"
        )]
        pub(crate) fn $fn_array_to(b: &[u8; $N * 8]) -> [u64; $N] {
            let mut r = [0; $N];
            for (ir, b) in (0..$N).zip(b.chunks_exact(8)) {
                r[ir] = u64::from_le_bytes(b.try_into().unwrap());
            }
            r
        }

        #[allow(
            clippy::allow_attributes,
            dead_code,
            reason = "not every width's slice conversion has a caller"
        )]
        pub(crate) fn $fn_slice_to(bytes: &[u8]) -> Option<[u64; $N]> {
            let Ok(as_array) = bytes.try_into() else {
                return None;
            };
            Some($fn_array_to(&as_array))
        }

        // Indexes rather than zipping `chunks_exact_mut`, which Aeneas cannot
        // translate, so `proofs/` can prove X25519's encoding.
        #[allow(
            clippy::allow_attributes,
            dead_code,
            reason = "not every width's encoding has a caller"
        )]
        #[expect(
            clippy::arithmetic_side_effects,
            clippy::indexing_slicing,
            reason = "i < N, so (i + 1) * 8 <= 8 * N, the length of r"
        )]
        pub(crate) fn $fn_to_bytes(v: &[u64; $N]) -> [u8; $N * 8] {
            let mut r = [0u8; $N * 8];
            for (i, word) in v.iter().enumerate() {
                r[i * 8..(i + 1) * 8].copy_from_slice(&word.to_le_bytes());
            }
            r
        }
    };
}

little_endian!(
    [u64; 4],
    little_endian_to_u64x4,
    little_endian_slice_to_u64x4,
    u64x4_to_little_endian
);
little_endian!(
    [u64; 8],
    little_endian_to_u64x8,
    little_endian_slice_to_u64x8,
    u64x8_to_little_endian
);

// Indexes rather than reversing `chunks_exact` and `chunks_exact_mut`, which
// Aeneas cannot translate, so `proofs/` can prove P-256's encoding. The
// compiled code is the same.
macro_rules! big_endian {
    ([u64; $N:literal], $fn_array_to:ident, $fn_slice_to:ident, $fn_slice_any_size_to:ident, $fn_to_bytes:ident) => {
        #[expect(clippy::arithmetic_side_effects, clippy::indexing_slicing, reason = "ir < N, so the slice is bytes 8 * (N - 1 - ir) to 8 * (N - ir) of 8 * N, and r[ir] is in bounds")]
        #[allow(
            clippy::allow_attributes,
            clippy::unwrap_used,
            reason = "b is 8 bytes; Clippy does not see the unwrap in a macro"
        )]
        pub(crate) fn $fn_array_to(b: &[u8; $N * 8]) -> [u64; $N] {
            let mut r = [0; $N];
            for ir in 0..$N {
                let b = &b[($N - 1 - ir) * 8..($N - ir) * 8];
                r[ir] = u64::from_be_bytes(b.try_into().unwrap());
            }
            r
        }

        #[allow(
            clippy::allow_attributes,
            dead_code,
            reason = "not every width's slice conversion has a caller"
        )]
        pub(crate) fn $fn_slice_to(bytes: &[u8]) -> Option<[u64; $N]> {
            let Ok(as_array) = bytes.try_into() else {
                return None;
            };
            Some($fn_array_to(&as_array))
        }

        pub(crate) fn $fn_slice_any_size_to(bytes: &[u8]) -> Option<[u64; $N]> {
            // short circuit for correct lengths
            if let Ok(array) = bytes.try_into() {
                return Some($fn_array_to(array));
            }

            #[expect(clippy::arithmetic_side_effects, clippy::indexing_slicing, reason = "the caller checked bytes.len() < 8 * N")]
            fn add_leading_zeroes(bytes: &[u8]) -> [u64; $N] {
                let mut tmp = [0u8; $N * 8];
                tmp[$N * 8 - bytes.len()..].copy_from_slice(bytes);
                $fn_array_to(&tmp)
            }

            fn remove_leading_zeroes(mut bytes: &[u8]) -> Option<[u64; $N]> {
                loop {
                    // remove the next leading zero
                    match bytes.split_first() {
                        Some((first, remain)) if *first == 0x00 => {
                            if let Ok(array) = remain.try_into() {
                                return Some($fn_array_to(array));
                            }
                            bytes = remain;
                        }
                        _ => return None,
                    }
                }
            }

            if bytes.len() < $N * 8 {
                Some(add_leading_zeroes(bytes))
            } else {
                remove_leading_zeroes(bytes)
            }
        }

        #[expect(clippy::arithmetic_side_effects, clippy::indexing_slicing, reason = "iv < N, so the slice is bytes 8 * (N - 1 - iv) to 8 * (N - iv) of 8 * N")]
        pub(crate) fn $fn_to_bytes(v: &[u64; $N]) -> [u8; $N * 8] {
            let mut r = [0u8; $N * 8];
            for iv in 0..$N {
                r[($N - 1 - iv) * 8..($N - iv) * 8].copy_from_slice(&v[iv].to_be_bytes());
            }
            r
        }
    };
}

big_endian!(
    [u64; 4],
    big_endian_to_u64x4,
    big_endian_slice_to_u64x4,
    big_endian_slice_any_size_to_u64x4,
    u64x4_to_big_endian
);
big_endian!(
    [u64; 6],
    big_endian_to_u64x6,
    big_endian_slice_to_u64x6,
    big_endian_slice_any_size_to_u64x6,
    u64x6_to_big_endian
);
big_endian!(
    [u64; 9],
    big_endian_to_u64x9,
    big_endian_slice_to_u64x9,
    big_endian_slice_any_size_to_u64x9,
    u64x9_to_big_endian
);

/// A byte array of an ML-DSA parameter set's length. Not `Array`,
/// which Aeneas's Lean would resolve to the trait inside `mid::util`: see
/// UPSTREAM.md, "Aeneas's Lean resolves a Rust item named `Array` to itself".
#[cfg(feature = "ml-dsa")]
pub trait ByteArray:
    Clone + core::fmt::Debug + AsRef<[u8]> + AsMut<[u8]> + Send + Sync + Unpin + 'static
{
    /// Every byte zero.
    #[doc(hidden)]
    fn zeroed() -> Self;
}

#[cfg(feature = "ml-dsa")]
impl<const LEN: usize> ByteArray for [u8; LEN] {
    fn zeroed() -> Self {
        [0; LEN]
    }
}

/// XORs a partial block with the corresponding suffix of buffered keystream.
#[expect(
    clippy::indexing_slicing,
    reason = "the cursor splits bytes to at most the remaining keystream length"
)]
pub(super) fn xor_keystream(bytes: &mut [u8], stream: &[u8]) {
    for i in 0..bytes.len() {
        bytes[i] ^= stream[i];
    }
}
