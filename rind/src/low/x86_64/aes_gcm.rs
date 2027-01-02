// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
//
//! Ref. <https://www.intel.com/content/dam/www/public/us/en/documents/white-papers/communications-ia-cryptographic-paper.pdf>

use super::aes::{AesKey, HwKey};
use super::aes_ctr;
use super::aes_gcm_avx::AvxKernel;
use super::ghash::{self, Clmul, Ghash, GhashTable, GhashTableAvx512};
use crate::low::ct_equal;

/// Encrypts `cipher_inout` in place under `nonce`, and returns its tag.
pub(crate) fn seal(
    key: &AesKey,
    table: &GhashTable,
    nonce: &[u8; 12],
    aad: &[u8],
    cipher_inout: &mut [u8],
) -> [u8; 16] {
    if let Some((hw_key, kernel)) = vale::<true>(key, table, aad, cipher_inout) {
        return kernel.seal(hw_key, nonce, aad, cipher_inout);
    }
    tagged::<true>(key, table, nonce, aad, cipher_inout)
}

/// Decrypts `cipher_inout` in place under `nonce`, and returns whether `tag`
/// is its tag, a secret.
pub(crate) fn open(
    key: &AesKey,
    table: &GhashTable,
    nonce: &[u8; 12],
    aad: &[u8],
    cipher_inout: &mut [u8],
    tag: &[u8; 16],
) -> bool {
    if let Some((hw_key, kernel)) = vale::<false>(key, table, aad, cipher_inout) {
        return kernel.open(hw_key, nonce, aad, cipher_inout, tag);
    }
    ct_equal(&tagged::<false>(key, table, nonce, aad, cipher_inout), tag)
}

/// Vale's AES-GCM, where the CPU runs it, it has a routine for the key size,
/// its proof covers the lengths, and it is the fastest path to encrypt (if
/// `ENC`) or decrypt the message.
fn vale<'a, const ENC: bool>(
    key: &'a AesKey,
    table: &'a GhashTable,
    aad: &[u8],
    cipher_inout: &[u8],
) -> Option<(&'a HwKey, &'a AvxKernel)> {
    let len = cipher_inout.len();
    if !(u32::try_from(aad.len()).is_ok() && u32::try_from(len).is_ok())
        || matches!(key, AesKey::Hw(HwKey::Aes192(_)))
    {
        return None;
    }
    match (key, table) {
        (AesKey::Hw(hw_key), GhashTable::Avx(_, kernel)) if !ENC || len >= AVX_VALE_SEAL_FROM => {
            Some((hw_key, kernel))
        }
        (AesKey::Hw(hw_key), GhashTable::VaesAvx2(.., kernel))
            if !ENC && len < VAES_AVX2_MINIMUM_CIPHER_LEN =>
        {
            Some((hw_key, kernel))
        }
        _ => None,
    }
}

fn tagged<const ENC: bool>(
    key: &AesKey,
    table: &GhashTable,
    nonce: &[u8; 12],
    aad: &[u8],
    cipher_inout: &mut [u8],
) -> [u8; 16] {
    tagged_from::<ENC>(key, table, counter_block(nonce), aad, cipher_inout)
}

/// GCM's first counter block for `iv`, of any length but zero: the 96-bit
/// nonce's, or else the GHASH of `iv` and its bit length.
pub(crate) fn initial_counter(table: &GhashTable, iv: &[u8]) -> [u8; 16] {
    if let Ok(nonce) = iv.try_into() {
        return counter_block(nonce);
    }
    let mut ghash = Ghash::new(table);
    ghash.add(iv);
    ghash.add_lengths(0, iv.len());
    ghash.tag(&[0; 16])
}

/// Encrypts (if `ENC`) or decrypts `cipher_inout` in place from the counter
/// block `y0`, and returns its tag.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "each slice length rounded up to blocks is at most 2^60, so their sum fits in usize"
)]
#[inline(always)]
pub(crate) fn tagged_from<const ENC: bool>(
    key: &AesKey,
    table: &GhashTable,
    y0: [u8; 16],
    aad: &[u8],
    cipher_inout: &mut [u8],
) -> [u8; 16] {
    if cipher_inout.len() <= 64
        && aad.len().div_ceil(16) + cipher_inout.len().div_ceil(16) < 8
        && let (AesKey::Hw(key), Some(table)) = (key, table.clmul())
    {
        return short::<ENC>(key, table, &y0, aad, cipher_inout);
    }
    // The wider paths load it whole.
    let y0 = ghash::one_store(y0);
    let mut ghash = Ghash::new(table);
    cipher::<ENC>(key, &mut ghash, &y0, aad, cipher_inout);
    ghash.add_lengths(aad.len(), cipher_inout.len());

    // Last, so its AES overlaps the GHASH before it.
    ghash.tag(&key.encrypt_block(&y0))
}

/// Encrypts (if `ENC`) or decrypts up to four blocks, with the tag's mask, in
/// one pass of AES. Packing the two independently padded inputs and lengths
/// into one GHASH tail lets Clmul::ghash use one reduction for the entire
/// record.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "tagged_from admits at most four message blocks and eight total, lengths included"
)]
// Out of line, as `seal` and `open` try faster paths first.
#[inline(never)]
fn short<const ENC: bool>(
    key: &HwKey,
    table: Clmul<'_>,
    y0: &[u8; 16],
    aad: &[u8],
    msg: &mut [u8],
) -> [u8; 16] {
    let a = aad.len().div_ceil(16);
    let m = msg.len().div_ceil(16);
    let n = a + m;

    // The mask, then the message's keystream. It runs before the rest is set
    // up, so the CPU starts it before the previous record's tag is done.
    let mut keystream = [[0u8; 16]; 5];
    aes_ctr::xor_first(key, y0, 1 + m, &mut keystream);

    let mut auth = [[0u8; 16]; 8];
    pack(&mut auth, aad);
    let (blocks, tail) = msg.as_chunks_mut::<16>();
    let whole = blocks.len();
    for i in 0..whole {
        let input = blocks[i];
        let output = xor(&input, &keystream[1 + i]);
        blocks[i] = output;
        auth[a + i] = if ENC { output } else { input };
    }
    if !tail.is_empty() {
        let input = u128::from_le_bytes(ghash::partial_block(tail));
        let output = input ^ u128::from_le_bytes(keystream[1 + whole]);
        ghash::store_partial(tail, output.to_le_bytes());
        // The ciphertext is without the unused keystream. Reading it back from
        // `tail` instead would wait for the stores just made.
        let hashed = if ENC {
            output & (u128::MAX >> (128 - 8 * tail.len()))
        } else {
            input
        };
        auth[a + whole] = ghash::one_store(hashed.to_le_bytes());
    }
    let lengths = ((aad.len() as u128 * 8) << 64) | (msg.len() as u128 * 8);
    auth[n] = ghash::one_store(lengths.to_be_bytes());

    let mut hash = [0; 16];
    table.ghash(&mut hash, &auth[..n + 1]);
    xor(&hash, &keystream[0])
}

/// Copies `bytes` to the first blocks of `out`, zero-padding the last.
#[expect(
    clippy::indexing_slicing,
    reason = "short's inputs fit its authentication buffer"
)]
#[expect(
    clippy::manual_memcpy,
    reason = "a call to memcpy costs more than these few blocks"
)]
#[inline(always)]
fn pack(out: &mut [[u8; 16]], bytes: &[u8]) {
    let (blocks, tail) = bytes.as_chunks::<16>();
    for i in 0..blocks.len() {
        out[i] = blocks[i];
    }
    if !tail.is_empty() {
        out[blocks.len()] = ghash::load_partial(tail);
    }
}

/// `a` XOR `b`, bytewise, which LLVM makes one vector operation: two words'
/// stores would stall the 16-byte loads that read them.
#[expect(clippy::indexing_slicing, reason = "i < 16")]
#[inline(always)]
pub(super) fn xor(a: &[u8; 16], b: &[u8; 16]) -> [u8; 16] {
    let mut out = *a;
    for i in 0..16 {
        out[i] ^= b[i];
    }
    out
}

/// GCM's first counter block for a 96-bit nonce: the nonce, then 1.
fn counter_block(nonce: &[u8; 12]) -> [u8; 16] {
    aes_ctr::counter_block(nonce, 1)
}

// AES-GCM encrypt (if `ENC` is `true`) or decrypt, on the fastest path for
// the CPU the key and GHASH table were made on and the message's length.
#[inline(always)]
fn cipher<const ENC: bool>(
    key: &AesKey,
    ghash: &mut Ghash<'_>,
    initial_counter: &[u8; 16],
    aad: &[u8],
    cipher_inout: &mut [u8],
) {
    let len = cipher_inout.len();
    let AesKey::Hw(hw_key) = key else {
        return composed::<ENC>(key, ghash, initial_counter, aad, cipher_inout);
    };
    match ghash.table {
        GhashTable::Avx512(GhashTableAvx512 { vaes, .. })
            if len >= VAES_AVX512_MINIMUM_CIPHER_LEN =>
        {
            ghash.add(aad);
            vaes.cipher::<ENC>(hw_key, initial_counter, ghash, cipher_inout);
        }
        GhashTable::VaesAvx2(vaes, _) if len >= VAES_AVX2_MINIMUM_CIPHER_LEN => {
            ghash.add(aad);
            vaes.cipher::<ENC>(hw_key, initial_counter, ghash, cipher_inout);
        }
        GhashTable::Ssse3(_) | GhashTable::Nohw(_) => {
            composed::<ENC>(key, ghash, initial_counter, aad, cipher_inout);
        }
        _ => by8::<ENC>(hw_key, ghash, initial_counter, aad, cipher_inout),
    }
}

/// AES-CTR and GHASH in separate passes, for a key without AES-NI, as aws-lc
/// composes vpaes and SSSE3 GHASH, or its SSE2 AES and integer GHASH: they
/// take turns over 3 KB at a time, as aws-lc's `GHASH_CHUNK`, which stays in
/// L1 and spreads each routine's setup.
#[expect(
    clippy::needless_range_loop,
    reason = "Aeneas translates no loop that writes through an iterator"
)]
#[expect(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "the 16-byte counter splits into 12 and 4 bytes, and i < groups.len()"
)]
fn composed<const ENC: bool>(
    key: &AesKey,
    ghash: &mut Ghash<'_>,
    initial_counter: &[u8; 16],
    aad: &[u8],
    cipher_inout: &mut [u8],
) {
    ghash.add(aad);

    let (nonce, ctr) = initial_counter.split_at(12);
    let nonce = nonce.try_into().unwrap();
    // The first counter block encrypts the tag.
    let mut ctr = u32::from_be_bytes(ctr.try_into().unwrap()).wrapping_add(1);

    let (groups, remainder) = cipher_inout.as_chunks_mut::<3072>();
    for i in 0..groups.len() {
        if !ENC {
            ghash.add(&groups[i]);
        }
        aes_ctr::apply(key, nonce, ctr, &mut groups[i]);
        if ENC {
            ghash.add(&groups[i]);
        }
        // The blocks in a group.
        ctr = ctr.wrapping_add(192);
    }

    if !ENC {
        ghash.add(remainder);
    }
    aes_ctr::apply(key, nonce, ctr, remainder);
    if ENC {
        ghash.add(remainder);
    }
}

/// Encrypts (if `ENC`) or decrypts with AES-CTR eight blocks at a time, and
/// GHASH in a pass of its own, over the ciphertext.
///
/// It is SSE-encoded on every CPU: VEX encoding measured no faster where the
/// CPU has AVX, and the 256- and 512-bit kernels that may run before it leave
/// the upper vector state clean.
#[expect(
    clippy::unwrap_used,
    reason = "the 16-byte counter splits into 12 and 4 bytes"
)]
fn by8<const ENC: bool>(
    key: &HwKey,
    ghash: &mut Ghash<'_>,
    initial_counter: &[u8; 16],
    aad: &[u8],
    cipher_inout: &mut [u8],
) {
    ghash.add(aad);
    if !ENC {
        ghash.add(cipher_inout);
    }

    let (nonce, ctr) = initial_counter.split_at(12);
    let nonce = nonce.try_into().unwrap();
    // The first counter block encrypts the tag.
    let ctr = u32::from_be_bytes(ctr.try_into().unwrap()).wrapping_add(1);
    let (chunks, tail) = cipher_inout.as_chunks_mut::<128>();
    key.ctr8(nonce, ctr, chunks);
    if !tail.is_empty() {
        // The counter advances by eight blocks for each full chunk above.
        let ctr = ctr.wrapping_add((chunks.len() as u32).wrapping_mul(8));
        aes_ctr::xor_tail(key, nonce, ctr, tail);
    }

    if ENC {
        ghash.add(cipher_inout);
    }
}

/// How many message bytes the 512-bit VAES kernels need to beat the by-8 path.
///
/// From here to 2 KB, the by-16 path that once ran below them took 0.97 to
/// 1.41 times their time on a Ryzen 9 9950X
/// ([rind#3080](https://github.com/kixel-ai/rind/pull/3080)). On a Zen 4 EPYC
/// 9V74, moving from it to them took 0.85 to 1.13 times as long
/// ([rind#3299](https://github.com/kixel-ai/rind/pull/3299)).
const VAES_AVX512_MINIMUM_CIPHER_LEN: usize = 256;

/// How many message bytes rind's copies of BoringSSL's 256-bit kernels need to beat the AVX
/// path, whose single blocks are quicker for short messages.
///
/// On Arrow Lake, under the same rind glue, aws-lc's `aesni_gcm_{en,de}crypt`
/// and Vale's six-block AES-CTR/GHASH kernels took 0.73 to 0.83× the time of
/// BoringSSL's VAES AVX2 kernel on E-cores and 1.37 to 1.74× on P-cores at
/// 1350 B, 16 KB, and in rustls bulk transfers. Keep BoringSSL on both core
/// types to retain the P-core speedup with feature-based dispatch.
///
/// Below this cutoff only opens use Vale. They measured
/// 0.83-1.09x the by-8 path's time on Zen 3 (median 0.95x), and 0.74-1.06x
/// on Arrow Lake's P-cores and 0.70-1.08x on its E-cores (medians 0.88x and
/// 0.90x), under an AAD of a partial block, as QUIC's and TLS's are, or of
/// whole ones. From 16 bytes its seals measured 1.04-1.46x on Zen 3 and
/// 0.94-1.38x on Arrow Lake, losing below 176 bytes on both.
///
/// The AVX-512 tier runs no Vale. Below 256 bytes its opens measured
/// 0.95-1.44x the by-8 path's time on Zen 5 (median 1.03x), 0.96-1.37x on
/// Granite Rapids (median 1.07x), and 0.70-1.14x on Zen 4 (median 1.00x),
/// and its seals lost on all three.
///
/// These ratios to the by-8 path predate its AES-NI assembly
/// ([rind#2946](https://github.com/kixel-ai/rind/pull/2946)), and timed the
/// intrinsics it replaced.
const VAES_AVX2_MINIMUM_CIPHER_LEN: usize = 256;

/// The message length from which Vale's AES-GCM seals on the AVX tier, which
/// opens with it at every length. On Coffee Lake (an i7-8700 and two
/// i7-8700Bs), under AADs of 5 to 32 bytes, its seals measured 0.94-1.19x
/// the by-8 path's time from 1 to 128 bytes (medians 1.04-1.06x), 0.93-0.98x
/// at 0, and 0.75-1.08x from 129 to 512 bytes (medians 0.90-0.91x), and its
/// opens 0.72-1.02x at every length. They predate the by-8 path's AES-NI
/// assembly ([rind#2946](https://github.com/kixel-ai/rind/pull/2946)) too.
const AVX_VALE_SEAL_FROM: usize = 129;

#[cfg(test)]
mod test;
