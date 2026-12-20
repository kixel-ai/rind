// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Poly1305 on `aarch64`.
//!
//! The long-block path uses the in-tree, Lean-checked AArch64 assembly from
//! `verified-garbage`. The scalar implementation remains the test reference.

pub(crate) use crate::low::generic::poly1305::Poly1305;

/// The 128-byte state consumed by the verified AArch64 Poly1305 routines.
///
/// The assembly stores the accumulator, clamped key, and a 16-byte partial
/// block in this layout. Keeping it in `u64`s also provides the alignment its
/// ABI requires.
#[repr(C, align(16))]
struct AssemblyState {
    words: [u64; 16],
}

impl crate::low::Zeroable for AssemblyState {}

impl AssemblyState {
    #[inline]
    fn new(key: &[u8; 32]) -> Self {
        let mut state = Self { words: [0; 16] };
        // SAFETY: both pointers refer to live, non-overlapping objects of the
        // sizes required by the verified routine, and AArch64 always has NEON.
        unsafe {
            asm_call!(unsafe extern "C" (crate::low::aarch64::vg::vg_poly1305_init::vg_poly1305_init)(
                &mut state.words, key
            ));
        }
        state
    }

    #[inline]
    fn add_blocks(&mut self, blocks: &[u8]) {
        if blocks.is_empty() {
            return;
        }
        // SAFETY: the slice length is an exact multiple of 16 and the
        // assembly only reads the stated number of blocks.
        unsafe {
            asm_call!(unsafe extern "C" (crate::low::aarch64::vg::vg_poly1305_blocks::vg_poly1305_blocks)(
                &mut self.words, blocks.as_ptr().cast(), blocks.len() / 16
            ));
        }
    }
}

/// Poly1305 over any length, for a message sealed in pieces.
pub(crate) struct Unbounded {
    state: AssemblyState,
    scalar: Poly1305,
    buffer: [u8; 16],
    buffered: usize,
}

impl crate::low::Zeroable for Unbounded {}

impl Unbounded {
    pub(crate) fn new(key: &[u8; 32]) -> Self {
        Self {
            state: AssemblyState::new(key),
            scalar: Poly1305::new(key),
            buffer: [0; 16],
            buffered: 0,
        }
    }

    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "buffered is at most 15 and all slice bounds are derived from the input length"
    )]
    pub(crate) fn add_bytes(&mut self, mut bytes: &[u8]) {
        self.scalar.add_bytes(bytes);
        if self.buffered != 0 {
            let take = (16 - self.buffered).min(bytes.len());
            self.buffer[self.buffered..self.buffered + take].copy_from_slice(&bytes[..take]);
            self.buffered += take;
            bytes = &bytes[take..];
            if self.buffered == 16 {
                self.state.add_blocks(&self.buffer);
                self.buffered = 0;
            }
        }

        let whole = bytes.len() & !15;
        self.state.add_blocks(&bytes[..whole]);
        bytes = &bytes[whole..];
        self.buffer[..bytes.len()].copy_from_slice(bytes);
        self.buffered = bytes.len();
    }

    pub(crate) fn finish(self) -> [u8; 16] {
        self.scalar.finish()
    }
}

#[cfg(test)]
#[path = "poly1305_test.rs"]
mod test;
