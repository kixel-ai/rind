// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! AES-GCM sealing of one message in pieces, from separate AES-CTR and GHASH
//! passes: the one-shot kernels finish the tag in the same call, and the
//! proven ones cannot stop part way without voiding their proofs.

use super::aes::check_gcm_lengths;
use super::aes_gcm::AesGcm;
use super::gcm_pieces::hash_aad;
use crate::Error;
use crate::low::{self, Entry, ZeroableBorrow, zeroable};

/// The most message bytes AES-GCM seals: its 32-bit counter runs from 2,
/// after the block that masks the tag.
const MAX_LEN: u64 = (1 << 36) - 32;

/// Whole blocks of counter mode between GHASH passes, so GHASH reads them
/// back from cache: aws-lc's `GHASH_CHUNK` of 3 KiB.
const CHUNK_BLOCKS: usize = 192;

/// An AES-GCM seal under way: the message so far is encrypted, and all but
/// its last partial block hashed.
pub(crate) struct GcmSealer<'a> {
    key: ZeroableBorrow<'a, AesGcm>,
    state: State,
}

// SAFETY: all zeroes is a valid value: `ZeroableBorrow` is `None`, and every other
// field is bytes or an integer.
zeroable!(unsafe impl Zeroable for GcmSealer<'_>);

impl<'a> GcmSealer<'a> {
    /// Starts sealing a message after hashing the joined AAD pieces.
    ///
    /// Fails with [`Error::WrongLength`] if the AAD is 2^61 bytes or longer.
    pub(crate) fn new(key: &'a AesGcm, nonce: &[u8; 12], aad: &[&[u8]]) -> Result<Self, Error> {
        let state = match aad {
            [] => State::new(key, nonce, &[])?,
            [piece] => State::new(key, nonce, piece)?,
            _ => {
                let (xi, aad_len) = hash_aad(key, aad)?;
                State {
                    nonce: *nonce,
                    counter: 2,
                    xi,
                    block: [0; 16],
                    aad_len,
                    len: 0,
                }
            }
        };
        Ok(Self {
            key: ZeroableBorrow::new(key),
            state,
        })
    }

    /// Encrypts the next piece of the message in place.
    ///
    /// Fails with [`Error::WrongLength`], leaving `inout` unchanged, if the
    /// message would pass 2^36 - 32 bytes.
    pub(crate) fn update(&mut self, inout: &mut [u8]) -> Result<(), Error> {
        self.state.update(self.key.get(), inout)
    }

    /// The key's length in bytes, which names its algorithm.
    pub(crate) fn key_len(&self) -> usize {
        self.key.get().key_len()
    }

    /// Hashes the last partial block, padded, and the lengths, and returns
    /// the tag.
    pub(crate) fn finish(&mut self) -> [u8; 16] {
        self.state.finish(self.key.get())
    }
}

/// Everything a seal holds but its key, which each step takes by argument:
/// Aeneas translates these steps, but not a borrow held across them.
struct State {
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

impl State {
    fn new(key: &AesGcm, nonce: &[u8; 12], aad: &[u8]) -> Result<Self, Error> {
        check_gcm_lengths(aad.len(), 0)?;
        let _entry = Entry::new_secret();
        let mut xi = [0u8; 16];
        let (blocks, tail) = aad.as_chunks::<16>();
        key.ghash(&mut xi, blocks);
        if !tail.is_empty() {
            key.ghash(&mut xi, &[padded(tail)]);
        }
        Ok(Self {
            nonce: *nonce,
            counter: 2,
            xi,
            block: [0; 16],
            aad_len: aad.len() as u64,
            len: 0,
        })
    }

    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "len % 16 < 16, so 16 - pos does not wrap, head <= inout.len(), and whole <= rest"
    )]
    fn update(&mut self, key: &AesGcm, inout: &mut [u8]) -> Result<(), Error> {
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

    #[expect(clippy::indexing_slicing, reason = "len % 16 < 16")]
    fn finish(&mut self, key: &AesGcm) -> [u8; 16] {
        let _entry = Entry::new_secret();
        let pos = (self.len % 16) as usize;
        if pos != 0 {
            key.ghash(&mut self.xi, &[padded(&self.block[..pos])]);
        }
        let lengths = (u128::from(self.aad_len) << 67) | (u128::from(self.len) << 3);
        key.ghash(&mut self.xi, &[lengths.to_be_bytes()]);

        // The first counter block's keystream masks the hash.
        let mut tag = self.xi;
        key.ctr(&self.nonce, 1, &mut tag);
        low::ct::public_slice(&mut tag);
        tag
    }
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

/// Encrypts and hashes whole blocks a bounded chunk at a time, and returns
/// the next counter.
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
#[cfg_attr(coverage_nightly, coverage(off))]
mod test;
