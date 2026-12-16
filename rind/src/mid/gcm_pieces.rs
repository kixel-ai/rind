// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! AES-GCM whose AAD comes in several pieces, from separate AES-CTR and GHASH
//! passes: the one-pass kernels take the AAD as one slice.
//!
//! Each function returns what its [`AesGcm`] namesake does of the AAD's
//! pieces joined, by SP 800-38D's definition: GHASH reads its input a block
//! at a time, so a block two pieces share is gathered before it is hashed.

use super::aes::{check_gcm_iv, check_gcm_lengths};
use super::aes_gcm::AesGcm;
use super::util::joined_len;
use crate::Error;
use crate::low::{self, Entry, ct_equal};

/// Bytes of counter mode between GHASH passes, so GHASH reads them back from
/// cache: aws-lc's `GHASH_CHUNK`.
const CHUNK: usize = 3 * 1024;

/// Encrypts `inout` in place under an IV of any length, and writes the first
/// `tag_out.len()` bytes of the tag, at most 16.
///
/// Fails as [`AesGcm::encrypt_any`] does, leaving `inout` unchanged.
#[expect(
    clippy::indexing_slicing,
    reason = "callers pass a tag_out of at most 16 bytes, the tag's length"
)]
pub(crate) fn encrypt(
    key: &AesGcm,
    iv: &[u8],
    aad: &[&[u8]],
    inout: &mut [u8],
    tag_out: &mut [u8],
) -> Result<(), Error> {
    let _entry = Entry::new_secret();
    let tag = tagged::<true>(key, iv, aad, inout)?;
    tag_out.copy_from_slice(&tag[..tag_out.len()]);

    low::ct::public_slice(inout);
    low::ct::public_slice(tag_out);
    Ok(())
}

/// Decrypts and verifies `inout` in place under an IV of any length, against
/// `tag`, the first `tag.len()` bytes of the tag, at most 16.
///
/// Fails as [`AesGcm::decrypt_any`] does, clearing `inout` if it does not
/// verify.
#[expect(
    clippy::indexing_slicing,
    reason = "callers pass a tag of the key's tag length, at most 16"
)]
pub(crate) fn decrypt(
    key: &AesGcm,
    iv: &[u8],
    aad: &[&[u8]],
    inout: &mut [u8],
    tag: &[u8],
) -> Result<(), Error> {
    let _entry = Entry::new_secret();
    let want = tagged::<false>(key, iv, aad, inout)?;
    let valid = ct_equal(&want[..tag.len()], tag);

    if low::ct::into_public(valid) {
        low::ct::public_slice(inout);
        Ok(())
    } else {
        // avoid unauthenticated plaintext leak
        inout.fill(0x00);
        Err(Error::DecryptFailed)
    }
}

/// Encrypts (if `ENC`) or decrypts `inout` in place, and returns its tag.
///
/// Fails with [`Error::WrongLength`], leaving `inout` unchanged, past GCM's
/// limits.
fn tagged<const ENC: bool>(
    key: &AesGcm,
    iv: &[u8],
    aad: &[&[u8]],
    inout: &mut [u8],
) -> Result<[u8; 16], Error> {
    check_gcm_iv(iv)?;
    check_gcm_lengths(0, inout.len())?;
    let (mut xi, aad_len) = hash_aad(key, aad)?;

    // GHASH makes any other IV's counter from the key, so it is a secret.
    let (nonce, first, ctr) = match <[u8; 12]>::try_from(iv) {
        Ok(nonce) => (nonce, 1, AesGcm::ctr as Ctr),
        Err(_) => {
            let (nonce, first) = hash_iv(key, iv);
            (nonce, first, AesGcm::ctr_secret_counter as Ctr)
        }
    };

    let len = inout.len() as u64;
    let mut counter = first.wrapping_add(1);
    for chunk in inout.chunks_mut(CHUNK) {
        if !ENC {
            hash_padded(key, &mut xi, chunk);
        }
        ctr(key, &nonce, counter, chunk);
        if ENC {
            hash_padded(key, &mut xi, chunk);
        }
        // Only the last chunk is short, and no chunk follows it.
        counter = counter.wrapping_add((CHUNK / 16) as u32);
    }

    // The first counter block's keystream masks the hash.
    key.ghash(&mut xi, &[lengths(aad_len, len)]);
    ctr(key, &nonce, first, &mut xi);
    Ok(xi)
}

/// [`AesGcm::ctr`]'s type.
type Ctr = fn(&AesGcm, &[u8; 12], u32, &mut [u8]);

/// The GHASH state after the AAD, `aad`'s pieces joined and padded with
/// zeroes to whole blocks, and the AAD's length.
///
/// Fails with [`Error::WrongLength`] if the AAD is 2^61 bytes or longer.
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "pos < 16, head is at most 16 - pos bytes, and as_chunks leaves a tail under 16"
)]
pub(super) fn hash_aad(key: &AesGcm, aad: &[&[u8]]) -> Result<([u8; 16], u64), Error> {
    let len = joined_len(aad)?;
    if len >= 1 << 61 {
        return Err(Error::WrongLength);
    }
    let _entry = Entry::new_secret();
    let mut xi = [0u8; 16];
    // The block the AAD so far ends in, when it is not whole blocks: `pos`
    // bytes, then zeroes.
    let mut block = [0u8; 16];
    let mut pos = 0;
    for piece in aad {
        let (head, rest) = piece.split_at(((16 - pos) % 16).min(piece.len()));
        block[pos..pos + head.len()].copy_from_slice(head);
        pos += head.len();
        if pos == 16 {
            key.ghash(&mut xi, &[block]);
            pos = 0;
        }

        let (blocks, tail) = rest.as_chunks::<16>();
        key.ghash(&mut xi, blocks);
        if !tail.is_empty() {
            block = [0; 16];
            block[..tail.len()].copy_from_slice(tail);
            pos = tail.len();
        }
    }
    if pos != 0 {
        key.ghash(&mut xi, &[block]);
    }
    Ok((xi, len))
}

/// GCM's first counter block for an `iv` other than 96 bits, as the 12 bytes
/// and the counter CTR takes.
fn hash_iv(key: &AesGcm, iv: &[u8]) -> ([u8; 12], u32) {
    let mut y0 = [0u8; 16];
    hash_padded(key, &mut y0, iv);
    key.ghash(&mut y0, &[lengths(0, iv.len() as u64)]);
    let [nonce @ .., a, b, c, d] = y0;
    (nonce, u32::from_be_bytes([a, b, c, d]))
}

/// Folds `data` into `xi`, padding its last block with zeroes.
#[expect(
    clippy::indexing_slicing,
    reason = "as_chunks leaves a tail under 16 bytes"
)]
fn hash_padded(key: &AesGcm, xi: &mut [u8; 16], data: &[u8]) {
    let (blocks, tail) = data.as_chunks::<16>();
    key.ghash(xi, blocks);
    if !tail.is_empty() {
        let mut last = [0u8; 16];
        last[..tail.len()].copy_from_slice(tail);
        key.ghash(xi, &[last]);
    }
}

/// GCM's last GHASH block: the bit lengths of the AAD and the message.
fn lengths(aad: u64, msg: u64) -> [u8; 16] {
    ((u128::from(aad) << 67) | (u128::from(msg) << 3)).to_be_bytes()
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod test;
