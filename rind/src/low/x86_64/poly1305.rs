// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Poly1305 on `x86_64`.
//!
//! One-shot separate-pass `Poly1305` (used only on CPUs without SSE4.1, which
//! also lack AVX2) is the Lean-proven scalar implementation in
//! `low::generic::poly1305`.
//!
//! [`Unbounded`], used by `aead::Sealer`, hashes over that same scalar
//! state. A call of [`VG_FROM`] bytes or more on a CPU with AVX2 hands the
//! whole blocks after the buffered bytes to pyca/verified-garbage's (VG's)
//! streaming update, `vg_poly1305_update_ifma` with AVX-512 IFMA, else
//! `vg_poly1305_update_avx2`, through a VG state that holds the reduced
//! accumulator and the clamped `r`, then takes back its accumulator. The
//! generic loop hashes the rest, and `finish` the tag.
//!
//! VG proves in Lean that its update meets RFC 8439 for a state that
//! represents the message so far, and leaves no secret in the registers,
//! the flags, or the stack below the caller's stack pointer, over its model
//! of the instructions, which `admin/prove vg` cosimulates.

use super::cpu::{HaveAvx2, HaveIfmaForVgPoly1305};
use super::vg;
use crate::low::Mcdt;
pub(crate) use crate::low::generic::poly1305::Poly1305;

/// The shortest call VG's update hashes. Below 32 blocks VG's vector
/// routines run their scalar loop, which the inlined generic loop beats.
const VG_FROM: usize = 512;

/// The longest call VG's update hashes: half the address space, the most a
/// slice holds, which the proof's SysV rule assumes of a call's lengths.
const VG_TO: usize = usize::MAX / 2;

/// Poly1305 over any length, for a message sealed in pieces.
pub(crate) struct Unbounded {
    poly: Poly1305,
    /// The bytes added so far, modulo 2^64: public, as the pieces' lengths
    /// are.
    count: u64,
}

// SAFETY: all zeroes is a valid state: an all-zero `Poly1305` and count.
unsafe impl crate::low::Zeroable for Unbounded {}

impl Unbounded {
    pub(crate) fn new(key: &[u8; 32]) -> Self {
        Self {
            poly: Poly1305::new(key),
            count: 0,
        }
    }

    pub(crate) fn add_bytes(&mut self, bytes: &[u8]) {
        let count = self.count;
        self.count = count.wrapping_add(bytes.len() as u64);
        if bytes.len() < VG_FROM || bytes.len() > VG_TO {
            return self.poly.add_bytes(bytes);
        }
        // `add_bytes_by` first fills the buffered bytes' block, so the
        // blocks follow the message's first `whole` bytes, modulo 2^64.
        let whole = count.wrapping_add(15) & !15;
        match (HaveIfmaForVgPoly1305::check(), HaveAvx2::check()) {
            (Some(t), _) => self
                .poly
                .add_bytes_by(bytes, |h, r, blocks| update_ifma(t, h, r, whole, blocks)),
            (None, Some(t)) => self
                .poly
                .add_bytes_by(bytes, |h, r, blocks| update_avx2(t, h, r, whole, blocks)),
            (None, None) => self.poly.add_bytes(bytes),
        }
    }

    pub(crate) fn finish(self) -> [u8; 16] {
        self.poly.finish()
    }
}

// VG's updates hash with `vpmuludq` or `vpmadd52luq`, which Intel's MXCSR
// mitigation covers. They enter it themselves and leave MXCSR as they set
// it, so each wrapper holds a restoring `Mcdt`: never inlined, holding it
// throughout, as `low::mcdt` requires.
//
// Each wrapper passes VG's 128-byte streaming state: the accumulator as a
// little-endian number in bytes 0-23, the key in bytes 24-55, here the
// clamped `r` and a zero `s`, which the update does not read, an empty
// buffer in bytes 56-71, and working space. `admin/vg-bridges` checks each
// body against the layout the proof binds.

/// `blocks` hashed after `count` bytes into the accumulator `h`, below
/// 2^130 - 5, under the clamped `r`, by VG's `vg_poly1305_update_ifma`.
#[inline(never)]
fn update_ifma(
    _: HaveIfmaForVgPoly1305,
    h: [u64; 3],
    r: [u64; 2],
    count: u64,
    blocks: &[[u8; 16]],
) -> [u64; 3] {
    let _mcdt = Mcdt::enter_restoring();
    let mut state = [
        h[0], h[1], h[2], r[0], r[1], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    ];
    let blocks = blocks.as_flattened();
    // SAFETY: `state` is 128 readable and writable bytes and `blocks`
    // `blocks.len()` readable ones; they are distinct objects, so neither
    // overlaps the other, the return address, or the stack below it, or
    // wraps the address space. The token proves the `avx`, `avx512f`, and
    // `avx512ifma` cpu features.
    unsafe {
        asm_call!(unsafe extern "sysv64" (vg::vg_poly1305_update_ifma::vg_poly1305_update_ifma)(&mut state, count, blocks.as_ptr(), blocks.len()))
    };
    [state[0], state[1], state[2]]
}

/// As [`update_ifma`], by VG's `vg_poly1305_update_avx2`.
#[inline(never)]
fn update_avx2(_: HaveAvx2, h: [u64; 3], r: [u64; 2], count: u64, blocks: &[[u8; 16]]) -> [u64; 3] {
    let _mcdt = Mcdt::enter_restoring();
    let mut state = [
        h[0], h[1], h[2], r[0], r[1], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    ];
    let blocks = blocks.as_flattened();
    // SAFETY: as in `update_ifma`, and the token proves the `avx` and
    // `avx2` cpu features.
    unsafe {
        asm_call!(unsafe extern "sysv64" (vg::vg_poly1305_update_avx2::vg_poly1305_update_avx2)(&mut state, count, blocks.as_ptr(), blocks.len()))
    };
    [state[0], state[1], state[2]]
}

#[cfg(test)]
#[path = "poly1305_test.rs"]
mod test;
