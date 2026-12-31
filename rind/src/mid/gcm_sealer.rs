// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! AES-GCM for what the one-shot functions cannot take, since they finish the
//! tag in the same call: a message sealed in pieces, and associated data in
//! several parts, which they read from one slice, and joining the parts would
//! allocate. A piece's whole blocks go through the one-shot path's stitched
//! kernel, where the CPU has one that takes them, and the rest through separate
//! AES-CTR and GHASH passes.

use super::aes::{check_gcm_iv, check_gcm_lengths};
use super::aes_gcm::AesGcm;
use super::util::{sole_part, total_len};
use crate::Error;
use crate::low::{self, Entry, ct_equal, zeroable};

/// The most message bytes AES-GCM seals: its 32-bit counter runs from 2,
/// after the block that masks the tag.
const MAX_LEN: u64 = (1 << 36) - 32;

/// Whole blocks of counter mode between GHASH passes, so GHASH reads them
/// back from cache: aws-lc's `GHASH_CHUNK` of 3 KiB.
const CHUNK_BLOCKS: usize = 192;

/// An AES-GCM seal under way: the message so far is encrypted, and all but its
/// last partial block hashed.
///
/// It holds everything but the key, which each step takes by argument: Aeneas
/// translates these steps, but not a borrow held across them.
pub struct State {
    nonce: [u8; 12],
    /// The counter of the next keystream block, which wraps to 0 only once
    /// the message reaches its limit and takes no more blocks.
    counter: u32,
    /// GHASH's state, in GCM's byte order.
    xi: [u8; 16],
    /// The block the message so far ends in, when it is not whole blocks:
    /// its ciphertext so far, then the keystream that has not been used.
    block: [u8; 16],
    aad_len: u64,
    len: u64,
}

// SAFETY: every field is bytes or an integer.
zeroable!(unsafe impl Zeroable for State);

impl State {
    /// Starts sealing a message under `key` and `nonce`, after hashing the
    /// concatenation of `aad`.
    ///
    /// Fails with [`Error::WrongLength`] if `aad` totals 2^61 bytes or more.
    pub(crate) fn new(key: &AesGcm, nonce: &[u8; 12], aad: &[&[u8]]) -> Result<Self, Error> {
        let aad_len = check_lengths(aad, 0)?;
        let _entry = Entry::new_secret();
        Ok(Self {
            nonce: *nonce,
            counter: 2,
            xi: hash_aad(key, aad),
            block: [0; 16],
            aad_len: aad_len as u64,
            len: 0,
        })
    }

    /// Encrypts the next piece of the message in place.
    ///
    /// Fails with [`Error::WrongLength`], leaving `inout` unchanged, if the
    /// message would pass 2^36 - 32 bytes.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "len % 16 < 16, so 16 - pos does not wrap, head <= inout.len(), and whole <= rest"
    )]
    pub(crate) fn update(&mut self, key: &AesGcm, inout: &mut [u8]) -> Result<(), Error> {
        let len = match self.len.checked_add(inout.len() as u64) {
            Some(len) if len <= MAX_LEN => len,
            _ => return Err(Error::WrongLength),
        };
        let _entry = Entry::new_secret();

        // First, the rest of a block the last piece ended in.
        let pos = (self.len % 16) as usize;
        let head = ((16 - pos) % 16).min(inout.len());
        xor_saved_block(&mut inout[..head], &mut self.block, pos);
        if pos != 0 && pos + head == 16 {
            key.ghash(&mut self.xi, &[self.block]);
        }

        // Slicing from `head`, the bounds below fold away.
        let rest = inout.len() - head;
        let whole = rest - rest % 16;
        self.counter = crypt_blocks(
            key,
            &self.nonce,
            self.counter,
            &mut self.xi,
            &mut inout[head..][..whole],
        );

        // A partial block keeps the rest of its keystream for the next piece.
        if whole < rest {
            self.block = [0; 16];
            key.ctr(&self.nonce, self.counter, &mut self.block);
            self.counter = self.counter.wrapping_add(1);
            xor_saved_block(&mut inout[head..][whole..], &mut self.block, 0);
        }

        self.len = len;
        low::ct::public_slice(inout);
        Ok(())
    }

    /// Hashes the last partial block, padded, and the lengths, and returns
    /// the tag.
    #[expect(clippy::indexing_slicing, reason = "len % 16 < 16")]
    pub(crate) fn finish(&mut self, key: &AesGcm) -> [u8; 16] {
        let _entry = Entry::new_secret();
        let pos = (self.len % 16) as usize;
        if pos != 0 {
            key.ghash(&mut self.xi, &[padded(&self.block[..pos])]);
        }
        key.ghash(&mut self.xi, &[lengths(self.aad_len, self.len)]);

        // The first counter block's keystream masks the hash.
        let mut tag = self.xi;
        key.ctr(&self.nonce, 1, &mut tag);
        low::ct::public_slice(&mut tag);
        tag
    }
}

/// The total length of `aad`, failing with [`Error::WrongLength`] if it or a
/// message of `len` bytes is past AES-GCM's limits.
pub(crate) fn check_lengths(aad: &[&[u8]], len: usize) -> Result<usize, Error> {
    let aad_len = total_len(aad)?;
    check_gcm_lengths(aad_len, len)?;
    Ok(aad_len)
}

// One part of associated data, or none, runs the fused kernels, which read it
// from one slice. More run separate passes over the cipher and its hash.

/// Encrypts as [`AesGcm::encrypt`] does, with associated data in any number of
/// parts.
pub(crate) fn seal(
    key: &AesGcm,
    nonce: &[u8; 12],
    aad: &[&[u8]],
    inout: &mut [u8],
    tag_out: &mut [u8; 16],
) -> Result<(), Error> {
    match sole_part(aad) {
        Some(aad) => key.encrypt(nonce, aad, inout, tag_out),
        None => seal_parts(key, nonce, aad, inout, tag_out),
    }
}

/// Decrypts as [`AesGcm::decrypt`] does, with associated data in any number of
/// parts.
pub(crate) fn open(
    key: &AesGcm,
    nonce: &[u8; 12],
    aad: &[&[u8]],
    inout: &mut [u8],
    tag: &[u8; 16],
) -> Result<(), Error> {
    match sole_part(aad) {
        Some(aad) => key.decrypt(nonce, aad, inout, tag),
        None => open_parts(key, nonce, aad, inout, tag),
    }
}

/// Encrypts as [`AesGcm::encrypt_any`] does, with associated data in any number
/// of parts.
pub(crate) fn seal_any(
    key: &AesGcm,
    iv: &[u8],
    aad: &[&[u8]],
    inout: &mut [u8],
    tag_out: &mut [u8],
) -> Result<(), Error> {
    match sole_part(aad) {
        Some(aad) => key.encrypt_any(iv, aad, inout, tag_out),
        None => seal_parts(key, iv, aad, inout, tag_out),
    }
}

/// Decrypts as [`AesGcm::decrypt_any`] does, with associated data in any number
/// of parts.
pub(crate) fn open_any(
    key: &AesGcm,
    iv: &[u8],
    aad: &[&[u8]],
    inout: &mut [u8],
    tag: &[u8],
) -> Result<(), Error> {
    match sole_part(aad) {
        Some(aad) => key.decrypt_any(iv, aad, inout, tag),
        None => open_parts(key, iv, aad, inout, tag),
    }
}

/// Seals a whole message under an IV of any length, with associated data in
/// any number of parts, and writes the first `tag_out.len()` bytes of the tag,
/// at most 16.
///
/// Fails with [`Error::WrongLength`], leaving `inout` unchanged, as
/// [`AesGcm::encrypt_any`] does.
#[expect(
    clippy::indexing_slicing,
    reason = "callers pass a tag_out of at most 16 bytes, the tag's length"
)]
fn seal_parts(
    key: &AesGcm,
    iv: &[u8],
    aad: &[&[u8]],
    inout: &mut [u8],
    tag_out: &mut [u8],
) -> Result<(), Error> {
    let _entry = Entry::new_secret();
    check_gcm_iv(iv)?;
    let aad_len = check_lengths(aad, inout.len())?;
    let (nonce, first) = initial_counter(key, iv);
    let mut xi = hash_aad(key, aad);
    message_ctr(key, iv, &nonce, first, inout);
    hash_padded(key, &mut xi, inout);
    let tag = masked_tag(key, &nonce, first, xi, aad_len, inout.len());
    tag_out.copy_from_slice(&tag[..tag_out.len()]);
    low::ct::public_slice(inout);
    low::ct::public_slice(tag_out);
    Ok(())
}

/// Opens as [`seal_parts`] seals, against `tag`, the first `tag.len()` bytes
/// of the tag, at most 16.
///
/// Fails as [`AesGcm::decrypt_any`] does.
#[expect(
    clippy::indexing_slicing,
    reason = "callers pass a tag of the key's tag length, at most 16"
)]
fn open_parts(
    key: &AesGcm,
    iv: &[u8],
    aad: &[&[u8]],
    inout: &mut [u8],
    tag: &[u8],
) -> Result<(), Error> {
    let _entry = Entry::new_secret();
    check_gcm_iv(iv)?;
    let aad_len = check_lengths(aad, inout.len())?;
    let (nonce, first) = initial_counter(key, iv);
    let mut xi = hash_aad(key, aad);
    hash_padded(key, &mut xi, inout);
    message_ctr(key, iv, &nonce, first, inout);
    let want = masked_tag(key, &nonce, first, xi, aad_len, inout.len());

    if low::ct::into_public(ct_equal(&want[..tag.len()], tag)) {
        low::ct::public_slice(inout);
        Ok(())
    } else {
        // avoid unauthenticated plaintext leak
        inout.fill(0x00);
        Err(Error::DecryptFailed)
    }
}

/// XORs a message with the keystream after the first counter block
/// `nonce || first`, which [`initial_counter`] gives for `iv`.
fn message_ctr(key: &AesGcm, iv: &[u8], nonce: &[u8; 12], first: u32, inout: &mut [u8]) {
    let counter = first.wrapping_add(1);
    if iv.len() == 12 {
        key.ctr(nonce, counter, inout);
    } else {
        // GHASH's key, a secret, picks the counter.
        key.ctr_from_secret(nonce, counter, inout);
    }
}

/// The tag of a message `xi` has hashed, after its associated data, under the
/// first counter block `nonce || first`.
fn masked_tag(
    key: &AesGcm,
    nonce: &[u8; 12],
    first: u32,
    mut xi: [u8; 16],
    aad_len: usize,
    len: usize,
) -> [u8; 16] {
    key.ghash(&mut xi, &[lengths(aad_len as u64, len as u64)]);
    // The first counter block's keystream masks the hash.
    key.ctr(nonce, first, &mut xi);
    xi
}

/// GCM's first counter block for `iv`, as its nonce and counter: the 96-bit
/// nonce's, or else the GHASH of `iv` and its bit length.
fn initial_counter(key: &AesGcm, iv: &[u8]) -> ([u8; 12], u32) {
    if let Ok(nonce) = iv.try_into() {
        return (nonce, 1);
    }
    let mut y0 = [0u8; 16];
    hash_padded(key, &mut y0, iv);
    key.ghash(&mut y0, &[lengths(0, iv.len() as u64)]);
    let [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p] = y0;
    (
        [a, b, c, d, e, f, g, h, i, j, k, l],
        u32::from_be_bytes([m, n, o, p]),
    )
}

/// GCM's last GHASH block: the bit lengths of the AAD and the message, each
/// under 2^61 bytes.
fn lengths(aad: u64, msg: u64) -> [u8; 16] {
    ((u128::from(aad) << 67) | (u128::from(msg) << 3)).to_be_bytes()
}

/// Folds `bytes`, padded with zeroes to whole blocks, into `xi`.
fn hash_padded(key: &AesGcm, xi: &mut [u8; 16], bytes: &[u8]) {
    let (blocks, tail) = bytes.as_chunks::<16>();
    key.ghash(xi, blocks);
    if !tail.is_empty() {
        key.ghash(xi, &[padded(tail)]);
    }
}

/// GHASH's state after the concatenation of `aad`, padded with zeroes to whole
/// blocks.
fn hash_aad(key: &AesGcm, aad: &[&[u8]]) -> [u8; 16] {
    let mut xi = [0u8; 16];
    let mut block = [0u8; 16];
    if hash_parts(key, &mut xi, &mut block, 0, aad, 0, aad.len()) != 0 {
        key.ghash(&mut xi, &[block]);
    }
    xi
}

/// Folds each of the `n` parts from `i` on into `xi`, but for a last partial
/// block, which it leaves in `block`, padded with zeroes, returning its length.
/// `block` starts with `used` bytes of such a block, fewer than 16.
///
/// It recurses by halves, as `total_len` does.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i + n <= parts.len()"
)]
fn hash_parts(
    key: &AesGcm,
    xi: &mut [u8; 16],
    block: &mut [u8; 16],
    used: usize,
    parts: &[&[u8]],
    i: usize,
    n: usize,
) -> usize {
    if n > 1 {
        let half = n / 2;
        let used = hash_parts(key, xi, block, used, parts, i, half);
        hash_parts(key, xi, block, used, parts, i + half, n - half)
    } else if n == 1 {
        hash_part(key, xi, block, used, parts[i])
    } else {
        used
    }
}

/// [`hash_parts`] for one part.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "used < 16, so 16 - used does not wrap, head <= part.len(), and used + head <= 16"
)]
fn hash_part(
    key: &AesGcm,
    xi: &mut [u8; 16],
    block: &mut [u8; 16],
    used: usize,
    part: &[u8],
) -> usize {
    // First, the rest of a block the last part ended in.
    let head = ((16 - used) % 16).min(part.len());
    block[used..used + head].copy_from_slice(&part[..head]);
    if used != 0 {
        if used + head < 16 {
            return used + head;
        }
        key.ghash(xi, &[*block]);
    }

    let (blocks, tail) = part[head..].as_chunks::<16>();
    key.ghash(xi, blocks);
    *block = padded(tail);
    tail.len()
}

/// A partial block, padded with zeroes.
#[inline(always)]
#[expect(
    clippy::indexing_slicing,
    reason = "the caller passes at most 16 bytes"
)]
fn padded(bytes: &[u8]) -> [u8; 16] {
    let mut block = [0u8; 16];
    block[..bytes.len()].copy_from_slice(bytes);
    block
}

/// XORs a piece with the saved stream and stores its ciphertext back in place.
#[inline(always)]
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "the caller passes a slice ending within the 16-byte saved block"
)]
fn xor_saved_block(input: &mut [u8], block: &mut [u8; 16], offset: usize) {
    let mut i = 0;
    while i < input.len() {
        input[i] ^= block[offset + i];
        block[offset + i] = input[i];
        i += 1;
    }
}

/// Encrypts and hashes whole blocks, in one pass or a bounded chunk at a time,
/// and returns the next counter.
#[inline(always)]
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "done < blocks.len(), and n <= blocks.len() - done"
)]
fn crypt_blocks(
    key: &AesGcm,
    nonce: &[u8; 12],
    mut counter: u32,
    xi: &mut [u8; 16],
    blocks: &mut [u8],
) -> u32 {
    if key.seal_blocks(nonce, counter, xi, blocks) {
        return counter.wrapping_add((blocks.len() / 16) as u32);
    }
    let mut done = 0;
    while done < blocks.len() {
        let n = (blocks.len() - done).min(16 * CHUNK_BLOCKS);
        let chunk = &mut blocks[done..][..n];
        key.ctr(nonce, counter, chunk);
        key.ghash(xi, chunk.as_chunks().0);
        counter = counter.wrapping_add((n / 16) as u32);
        done += n;
    }
    counter
}

#[cfg(test)]
mod test;
