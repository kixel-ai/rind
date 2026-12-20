// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Poly1305 on `aarch64`.
//!
//! The streaming path uses the in-tree AArch64 assembly from
//! `verified-garbage` for initialization, blocks, and finalization. The Rust
//! wrapper is an assumed proof boundary. The scalar implementation remains the
//! test reference.

use crate::low::aarch64::vg::vg_poly1305_finalize_scratch::vg_poly1305_finalize_scratch;
#[cfg(test)]
pub(crate) use crate::low::generic::poly1305::Poly1305;

#[inline(never)]
unsafe extern "C" fn call_poly1305_blocks(state: *mut u64, blocks: *const u8, count: u64) {
    // SAFETY: the caller passes the state, block pointer, and exact block count
    // required by the verified AArch64 routine. The C clobber set covers its
    // register and condition-code effects.
    unsafe {
        core::arch::asm!(
            "bl {blocks}",
            blocks = sym crate::low::aarch64::vg::vg_poly1305_blocks::vg_poly1305_blocks,
            in("x0") state,
            in("x1") blocks,
            in("x2") count,
            clobber_abi("C"),
        );
    }
}

#[inline(never)]
unsafe extern "C" fn call_poly1305_finalize(state: *mut u64, buffered: u64, out: *mut u8) {
    // SAFETY: the caller passes live state, output, and public buffered length
    // values. The C clobber set covers the verified routine's effects.
    unsafe {
        core::arch::asm!(
            "bl {finalize}",
            finalize = sym vg_poly1305_finalize_scratch,
            in("x0") state,
            in("x1") buffered,
            in("x2") out,
            clobber_abi("C"),
        );
    }
}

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
            asm_call!(unsafe extern "C" call_poly1305_blocks(
                self.words.as_mut_ptr(),
                blocks.as_ptr(),
                (blocks.len() / 16) as u64,
            ));
        }
    }

    #[inline]
    fn finish(&mut self, buffered: usize) -> [u8; 16] {
        let mut out = [0u8; 16];
        // SAFETY: the finalizer's state and output regions are live and
        // writable. It only reads `buffered` bytes from the state's 16-byte
        // buffer and the public count controls that access.
        unsafe {
            asm_call!(unsafe extern "C" call_poly1305_finalize(
                self.words.as_mut_ptr(),
                buffered as u64,
                out.as_mut_ptr(),
            ));
        }
        out
    }
}

/// Poly1305 over any length, for a message sealed in pieces.
pub(crate) struct Unbounded {
    state: AssemblyState,
    buffer: [u8; 16],
    buffered: usize,
}

impl crate::low::Zeroable for Unbounded {}

impl Unbounded {
    pub(crate) fn new(key: &[u8; 32]) -> Self {
        Self {
            state: AssemblyState::new(key),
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

        if bytes.is_empty() {
            return;
        }

        let whole = bytes.len() & !15;
        self.state.add_blocks(&bytes[..whole]);
        bytes = &bytes[whole..];
        self.buffer[..bytes.len()].copy_from_slice(bytes);
        self.buffered = bytes.len();
    }

    pub(crate) fn finish(mut self) -> [u8; 16] {
        // SAFETY: the state buffer is exactly 16 bytes and `buffered` is at
        // most 15, so this copies only within the state allocation.
        unsafe {
            let bytes = self.state.words.as_mut_ptr().cast::<u8>().add(56);
            core::ptr::write_bytes(bytes, 0, 16);
            core::ptr::copy_nonoverlapping(self.buffer.as_ptr(), bytes, self.buffered);
        }
        self.state.finish(self.buffered)
    }
}

#[cfg(test)]
#[path = "poly1305_test.rs"]
mod test;
