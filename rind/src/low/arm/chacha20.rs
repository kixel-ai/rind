// Copyright (c) 2016-2022 INRIA, CMU and Microsoft Corporation
// Copyright (c) 2022-2023 HACL* Contributors
// Copyright 2023 Cryspen Sarl
// SPDX-License-Identifier: Apache-2.0
//
// ChaCha20's state setup, from HACL*'s verified `Hacl_Chacha20` as
// libcrux-chacha20poly1305 0.0.10 ships it (`src/hacl/chacha20.rs`), with its
// endian helper inlined and its three setup loops written as plain Rust loops
// so `rind` takes no `libcrux-hacl-rs` or `libcrux-macros` dependency. The
// keystream is aws-lc's, in `chacha_armv4`, which measured faster than HACL*'s
// block function at every message length. QUIC header protection's lone block
// skips this setup and runs HACL*'s rounds in `generic::chacha20`, which took
// 0.79 of `chacha_armv4`'s time for it on a Neoverse-N2.

use super::chacha_armv4::chacha20_ctr32;
use super::cpu::HaveNeon;

#[expect(
    non_upper_case_globals,
    reason = "keeps the HACL* constant name referenced by proofs/"
)]
pub(crate) const chacha20_constants: [u32; 4] =
    [0x61707865u32, 0x3320646eu32, 0x79622d32u32, 0x6b206574u32];

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "chacha20_init passes at least 4 bytes from the 32-byte key or 12-byte nonce"
)]
fn load32_le(b: &[u8]) -> u32 {
    u32::from_le_bytes([b[0], b[1], b[2], b[3]])
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "ctx is 16 words, k 32 bytes and n 12, as ChaCha20::new passes them, so i < 8 \
              and 3 index ctx[..4], ctx[4..12] and ctx[13..16] and 4 * i + 4 <= 32, 12"
)]
fn chacha20_init(ctx: &mut [u32], k: &[u8], n: &[u8], ctr: u32) {
    ctx[..4].copy_from_slice(&chacha20_constants);
    for i in 0..8 {
        ctx[4 + i] = load32_le(&k[4 * i..]);
    }
    ctx[12] = ctr;
    for i in 0..3 {
        ctx[13 + i] = load32_le(&n[4 * i..]);
    }
}

pub(crate) struct ChaCha20 {
    ctx: [u32; 16],
    neon: Option<HaveNeon>,
}

impl ChaCha20 {
    /// `nonce` is the little-endian block counter followed by the 96-bit nonce.
    pub(crate) fn new(key: &[u8; 32], nonce: &[u8; 16]) -> Self {
        let mut ctx = [0u32; 16];
        // The initializer takes a slice. Binding the array tail here hits
        // "Aeneas cannot translate an array tail bound by a pattern" in UPSTREAM.md.
        let [c0, c1, c2, c3, ..] = nonce;
        chacha20_init(
            &mut ctx,
            key,
            &nonce[4..],
            u32::from_le_bytes([*c0, *c1, *c2, *c3]),
        );
        Self {
            ctx,
            neon: HaveNeon::check(),
        }
    }

    /// XORs the keystream into `buffer`, starting at the current block, then
    /// moves the counter past every block it touched.
    pub(crate) fn cipher(&mut self, buffer: &mut [u8]) {
        chacha20_ctr32(&self.ctx, buffer, self.neon);
        self.ctx[12] = self.ctx[12].wrapping_add(buffer.len().div_ceil(64) as u32);
    }
}
