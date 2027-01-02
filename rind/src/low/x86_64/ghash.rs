// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
//
//! Refs.
//! - <https://www.intel.com/content/dam/www/public/us/en/documents/software-support/enabling-high-performance-gcm.pdf>
//! - <https://www.intel.com/content/dam/develop/external/us/en/documents/clmul-wp-rev-2-02-2014-04-20.pdf>
//! - <https://patchwork.kernel.org/project/linux-crypto/patch/20240527075626.142576-3-ebiggers@kernel.org/>
//! - <https://github.com/google/boringssl/blob/d5440dd2c2c500ac2d3bba4afec47a054b4d99ae/crypto/fipsmodule/aes/asm/aes-gcm-avx512-x86_64.pl>
//!
//! The latter two especially, as we're using the arithmetic from those.

use super::aes_gcm_avx::AvxKernel;
use super::aes_gcm_vaes::VaesKernel;
use super::cpu::{
    HaveAesHardware, HaveAvx512ForAesGcm, HaveAvxMovbeForAesGcm, HaveSsse3, HaveVaesAvx2ForAesGcm,
};
use super::ghash_nohw::NohwTable;
use super::ghash_ssse3_x86_64::Ssse3Table;
use crate::low;

#[derive(Clone)]
pub(crate) enum GhashTable {
    Clmul(ClmulTable),
    /// VAES without AVX-512: Vale's AES-GCM or the PCLMULQDQ path for short
    /// messages, and BoringSSL's 256-bit kernel for long ones, whose table
    /// the PCLMULQDQ path reads as it is.
    VaesAvx2(VaesKernel, AvxKernel),
    /// AVX and MOVBE without VAES: Vale's AES-GCM, and the PCLMULQDQ path
    /// for an AAD or message of 2^32 bytes or more, beyond Vale's proof.
    Avx(ClmulTable, AvxKernel),
    Avx512(GhashTableAvx512),
    /// SSSE3's, which the table picks when the CPU lacks AES-NI or
    /// PCLMULQDQ.
    Ssse3(Ssse3Table),
    /// Integer code's, which the table picks when the CPU also lacks SSSE3.
    Nohw(NohwTable),
}

impl GhashTable {
    pub(crate) fn new(h: u128) -> Self {
        let Some(hw) = HaveAesHardware::check() else {
            return match HaveSsse3::check() {
                Some(token) => Self::Ssse3(Ssse3Table::new(&h.to_be_bytes(), token)),
                None => Self::Nohw(NohwTable::new(&h.to_be_bytes())),
            };
        };
        if let Some(token) = HaveAvx512ForAesGcm::check() {
            return Self::Avx512(GhashTableAvx512::new(h, token));
        }
        if let Some(token) = HaveVaesAvx2ForAesGcm::check() {
            let vaes = VaesKernel::avx2(h, token);
            let vale = AvxKernel::new(vaes.low_powers(), h, token.avx_movbe());
            return Self::VaesAvx2(vaes, vale);
        }
        if let Some(token) = HaveAvxMovbeForAesGcm::check() {
            let table = ClmulTable::new(h, hw);
            let kernel = AvxKernel::new(table.clmul(), h, token);
            return Self::Avx(table, kernel);
        }

        Self::Clmul(ClmulTable::new(h, hw))
    }

    /// The powers the PCLMULQDQ path multiplies by, on every CPU with
    /// PCLMULQDQ.
    pub(crate) fn clmul(&self) -> Option<Clmul<'_>> {
        match self {
            Self::Clmul(table) | Self::Avx(table, _) => Some(table.clmul()),
            Self::VaesAvx2(vaes, _) | Self::Avx512(GhashTableAvx512 { vaes, .. }) => {
                Some(vaes.low_powers())
            }
            Self::Ssse3(_) | Self::Nohw(_) => None,
        }
    }
}

impl Drop for GhashTable {
    fn drop(&mut self) {
        low::zeroise_value(self);
    }
}

// SAFETY: all-zero is the `Clmul` variant of all-zero powers.
unsafe impl low::generic::zeroise::Zeroable for GhashTable {}

/// Powers of a GHASH key for PCLMULQDQ, on a CPU without VAES. Only a
/// `HaveAesHardware` token builds one.
#[repr(C, align(16))]
#[derive(Clone)]
pub(crate) struct ClmulTable {
    /// H^8 down to H^1, as [`Clmul`] views them.
    powers: [[u8; 16]; 8],
}

impl ClmulTable {
    pub(crate) fn new(h: u128, _: HaveAesHardware) -> Self {
        let mut powers = [[0; 16]; 8];
        powers[7] = shift_key(h).to_le_bytes();
        // SAFETY: the token proves the CPU has PCLMULQDQ.
        unsafe { key_powers(&mut powers) };
        Self { powers }
    }

    pub(crate) fn clmul(&self) -> Clmul<'_> {
        Clmul(&self.powers)
    }
}

/// `h` over x, its bits in GHASH's order, as the multiplies take the key's
/// powers: they give the product of their operands times x.
fn shift_key(h: u128) -> u128 {
    // All ones if `h` holds x^0, else zero.
    let carry = low::ct::opaque(0u64.wrapping_sub((h >> 127) as u64));
    let carry = (u128::from(carry) << 64) | u128::from(carry);
    (h << 1) ^ (carry & GF128_X_INVERSE)
}

/// Powers of a GHASH key, H^8 down to H^1, which the PCLMULQDQ path
/// multiplies by: a view of a [`ClmulTable`], or of the table a VAES kernel
/// already holds, so it is not copied. Both tables require CPU tokens,
/// so a `Clmul` proves the CPU has PCLMULQDQ and SSSE3.
#[derive(Clone, Copy)]
pub(crate) struct Clmul<'a>(&'a [[u8; 16]; 8]);

impl<'a> Clmul<'a> {
    /// Both VAES widths require PCLMULQDQ and SSSE3.
    pub(crate) fn new(powers: &'a [[u8; 16]; 8], _: &VaesKernel) -> Self {
        Self(powers)
    }

    /// The GHASH key powers in the layout Vale's AES-GCM reads, for the
    /// GHASH key `h` these are powers of.
    pub(crate) fn vale_hkeys(self, h: u128) -> [[u8; 16]; 8] {
        let [.., h6, h5, h4, h3, h2, h1] = *self.0;
        [h1, h2, h.to_le_bytes(), h3, h4, [0; 16], h5, h6]
    }

    /// Folds `blocks` into the state `xi`, in GCM's byte order.
    #[inline]
    pub(super) fn ghash(self, xi: &mut [u8; 16], blocks: &[[u8; 16]]) {
        if !blocks.is_empty() {
            // SAFETY: a `Clmul` proves the CPU has PCLMULQDQ and SSSE3,
            // and the check above excludes empty inputs.
            unsafe { hash_blocks(xi, self.0, blocks) };
        }
    }
}

/// Fills a key's table, H^8 down to H, from the H in its last row.
///
/// It multiplies as a tree, so the longest chain of dependent multiplies is
/// three rather than seven, and keeps the powers it reuses in registers.
#[target_feature(enable = "pclmulqdq")]
#[inline(never)]
fn key_powers(powers: &mut [[u8; 16]; 8]) {
    // SAFETY: the target feature is enabled. The block reads and writes only
    // the 128 bytes of `powers`. It leaves xmm10 to xmm15 alone, but its
    // proof's calling rule allows it all sixteen.
    unsafe {
        core::arch::asm!(
            // xmm1 is the reduction's constant, and xmm0 is H. Rust may have just
            // stored H as two words, which one 16-byte load would wait for.
            "movabs rax, 0xc200000000000000",
            "movq xmm1, rax",
            "mov rax, [rdi + 112]",
            "movq xmm0, rax",
            "mov rax, [rdi + 120]",
            "movq xmm2, rax",
            "punpcklqdq xmm0, xmm2",
            // H^2
            "movdqa xmm3, xmm0",
            "pclmulqdq xmm3, xmm0, 0x00",
            "movdqa xmm5, xmm0",
            "pclmulqdq xmm5, xmm0, 0x11",
            "pshufd xmm4, xmm0, 0x4e",
            "pxor xmm4, xmm0",
            "pshufd xmm6, xmm0, 0x4e",
            "pxor xmm6, xmm0",
            "pclmulqdq xmm4, xmm6, 0x00",
            "pxor xmm4, xmm3",
            "pxor xmm4, xmm5",
            "pshufd xmm2, xmm3, 0x4e",
            "pclmulqdq xmm3, xmm1, 0x00",
            "pxor xmm4, xmm2",
            "pxor xmm4, xmm3",
            "pshufd xmm2, xmm4, 0x4e",
            "pclmulqdq xmm4, xmm1, 0x00",
            "pxor xmm2, xmm5",
            "pxor xmm2, xmm4",
            "movdqu [rdi + 96], xmm2",
            "movdqa xmm7, xmm2",
            // H^3
            "movdqa xmm3, xmm7",
            "pclmulqdq xmm3, xmm0, 0x00",
            "movdqa xmm5, xmm7",
            "pclmulqdq xmm5, xmm0, 0x11",
            "pshufd xmm4, xmm7, 0x4e",
            "pxor xmm4, xmm7",
            "pshufd xmm6, xmm0, 0x4e",
            "pxor xmm6, xmm0",
            "pclmulqdq xmm4, xmm6, 0x00",
            "pxor xmm4, xmm3",
            "pxor xmm4, xmm5",
            "pshufd xmm2, xmm3, 0x4e",
            "pclmulqdq xmm3, xmm1, 0x00",
            "pxor xmm4, xmm2",
            "pxor xmm4, xmm3",
            "pshufd xmm2, xmm4, 0x4e",
            "pclmulqdq xmm4, xmm1, 0x00",
            "pxor xmm2, xmm5",
            "pxor xmm2, xmm4",
            "movdqu [rdi + 80], xmm2",
            "movdqa xmm8, xmm2",
            // H^4
            "movdqa xmm3, xmm7",
            "pclmulqdq xmm3, xmm7, 0x00",
            "movdqa xmm5, xmm7",
            "pclmulqdq xmm5, xmm7, 0x11",
            "pshufd xmm4, xmm7, 0x4e",
            "pxor xmm4, xmm7",
            "pshufd xmm6, xmm7, 0x4e",
            "pxor xmm6, xmm7",
            "pclmulqdq xmm4, xmm6, 0x00",
            "pxor xmm4, xmm3",
            "pxor xmm4, xmm5",
            "pshufd xmm2, xmm3, 0x4e",
            "pclmulqdq xmm3, xmm1, 0x00",
            "pxor xmm4, xmm2",
            "pxor xmm4, xmm3",
            "pshufd xmm2, xmm4, 0x4e",
            "pclmulqdq xmm4, xmm1, 0x00",
            "pxor xmm2, xmm5",
            "pxor xmm2, xmm4",
            "movdqu [rdi + 64], xmm2",
            "movdqa xmm9, xmm2",
            // H^5
            "movdqa xmm3, xmm9",
            "pclmulqdq xmm3, xmm0, 0x00",
            "movdqa xmm5, xmm9",
            "pclmulqdq xmm5, xmm0, 0x11",
            "pshufd xmm4, xmm9, 0x4e",
            "pxor xmm4, xmm9",
            "pshufd xmm6, xmm0, 0x4e",
            "pxor xmm6, xmm0",
            "pclmulqdq xmm4, xmm6, 0x00",
            "pxor xmm4, xmm3",
            "pxor xmm4, xmm5",
            "pshufd xmm2, xmm3, 0x4e",
            "pclmulqdq xmm3, xmm1, 0x00",
            "pxor xmm4, xmm2",
            "pxor xmm4, xmm3",
            "pshufd xmm2, xmm4, 0x4e",
            "pclmulqdq xmm4, xmm1, 0x00",
            "pxor xmm2, xmm5",
            "pxor xmm2, xmm4",
            "movdqu [rdi + 48], xmm2",
            // H^6
            "movdqa xmm3, xmm9",
            "pclmulqdq xmm3, xmm7, 0x00",
            "movdqa xmm5, xmm9",
            "pclmulqdq xmm5, xmm7, 0x11",
            "pshufd xmm4, xmm9, 0x4e",
            "pxor xmm4, xmm9",
            "pshufd xmm6, xmm7, 0x4e",
            "pxor xmm6, xmm7",
            "pclmulqdq xmm4, xmm6, 0x00",
            "pxor xmm4, xmm3",
            "pxor xmm4, xmm5",
            "pshufd xmm2, xmm3, 0x4e",
            "pclmulqdq xmm3, xmm1, 0x00",
            "pxor xmm4, xmm2",
            "pxor xmm4, xmm3",
            "pshufd xmm2, xmm4, 0x4e",
            "pclmulqdq xmm4, xmm1, 0x00",
            "pxor xmm2, xmm5",
            "pxor xmm2, xmm4",
            "movdqu [rdi + 32], xmm2",
            // H^7
            "movdqa xmm3, xmm9",
            "pclmulqdq xmm3, xmm8, 0x00",
            "movdqa xmm5, xmm9",
            "pclmulqdq xmm5, xmm8, 0x11",
            "pshufd xmm4, xmm9, 0x4e",
            "pxor xmm4, xmm9",
            "pshufd xmm6, xmm8, 0x4e",
            "pxor xmm6, xmm8",
            "pclmulqdq xmm4, xmm6, 0x00",
            "pxor xmm4, xmm3",
            "pxor xmm4, xmm5",
            "pshufd xmm2, xmm3, 0x4e",
            "pclmulqdq xmm3, xmm1, 0x00",
            "pxor xmm4, xmm2",
            "pxor xmm4, xmm3",
            "pshufd xmm2, xmm4, 0x4e",
            "pclmulqdq xmm4, xmm1, 0x00",
            "pxor xmm2, xmm5",
            "pxor xmm2, xmm4",
            "movdqu [rdi + 16], xmm2",
            // H^8
            "movdqa xmm3, xmm9",
            "pclmulqdq xmm3, xmm9, 0x00",
            "movdqa xmm5, xmm9",
            "pclmulqdq xmm5, xmm9, 0x11",
            "pshufd xmm4, xmm9, 0x4e",
            "pxor xmm4, xmm9",
            "pshufd xmm6, xmm9, 0x4e",
            "pxor xmm6, xmm9",
            "pclmulqdq xmm4, xmm6, 0x00",
            "pxor xmm4, xmm3",
            "pxor xmm4, xmm5",
            "pshufd xmm2, xmm3, 0x4e",
            "pclmulqdq xmm3, xmm1, 0x00",
            "pxor xmm4, xmm2",
            "pxor xmm4, xmm3",
            "pshufd xmm2, xmm4, 0x4e",
            "pclmulqdq xmm4, xmm1, 0x00",
            "pxor xmm2, xmm5",
            "pxor xmm2, xmm4",
            "movdqu [rdi], xmm2",
            in("rdi") powers.as_mut_ptr(),
            out("rax") _,
            out("xmm0") _,
            out("xmm1") _,
            out("xmm2") _,
            out("xmm3") _,
            out("xmm4") _,
            out("xmm5") _,
            out("xmm6") _,
            out("xmm7") _,
            out("xmm8") _,
            out("xmm9") _,
            out("xmm10") _,
            out("xmm11") _,
            out("xmm12") _,
            out("xmm13") _,
            out("xmm14") _,
            out("xmm15") _,
            options(nostack),
        );
    }
}

/// Folds one or more `blocks` into the state `xi`, for a table of the key's
/// powers.
///
/// It takes up to eight blocks at a time: block `i` of `n` is multiplied by
/// H^(n-i), so their sum needs one reduction rather than one per block.
///
/// # Safety
///
/// The CPU must support PCLMULQDQ and SSSE3, and `blocks` must be nonempty.
/// The assembly loads the first block before testing the count.
#[target_feature(enable = "pclmulqdq,ssse3")]
#[inline(never)]
unsafe fn hash_blocks(xi: &mut [u8; 16], powers: &[[u8; 16]; 8], blocks: &[[u8; 16]]) {
    // SAFETY: the target features are enabled. The block reads and writes the
    // 16 bytes of `xi`, and reads the 128 of `powers` and the
    // `16 * blocks.len()` of `blocks`, which is not empty. It leaves xmm9 to
    // xmm15 alone, but its proof's calling rule allows it all sixteen.
    unsafe {
        core::arch::asm!(
            // xmm0 reverses bytes, xmm1 is the reduction's constant, and xmm2
            // the state.
            "movabs rax, 0x08090a0b0c0d0e0f",
            "movq xmm0, rax",
            "movabs rax, 0x0001020304050607",
            "movq xmm1, rax",
            "punpcklqdq xmm0, xmm1",
            "movabs rax, 0xc200000000000000",
            "movq xmm1, rax",
            "movdqu xmm2, [rdi]",
            "pshufb xmm2, xmm0",
            "2:",
            // The next rax blocks, at most eight, and the power for the first.
            "mov eax, 8",
            "cmp rcx, 8",
            "cmovb rax, rcx",
            "sub rcx, rax",
            "mov r9, rax",
            "shl r9, 4",
            "lea r8, [rsi + 128]",
            "sub r8, r9",
            // The low, middle and high thirds of the sum.
            "pxor xmm3, xmm3",
            "pxor xmm4, xmm4",
            "pxor xmm5, xmm5",
            "movdqu xmm6, [rdx]",
            "pshufb xmm6, xmm0",
            "pxor xmm6, xmm2",
            "movdqu xmm7, [r8]",
            "movdqa xmm8, xmm6",
            "pclmulqdq xmm8, xmm7, 0x00",
            "pxor xmm3, xmm8",
            "movdqa xmm8, xmm6",
            "pclmulqdq xmm8, xmm7, 0x11",
            "pxor xmm5, xmm8",
            "pshufd xmm8, xmm6, 0x4e",
            "pxor xmm8, xmm6",
            "pshufd xmm6, xmm7, 0x4e",
            "pxor xmm6, xmm7",
            "pclmulqdq xmm8, xmm6, 0x00",
            "pxor xmm4, xmm8",
            "add rdx, 16",
            "add r8, 16",
            "sub rax, 1",
            "jz 4f",
            "3:",
            "movdqu xmm6, [rdx]",
            "pshufb xmm6, xmm0",
            "movdqu xmm7, [r8]",
            "movdqa xmm8, xmm6",
            "pclmulqdq xmm8, xmm7, 0x00",
            "pxor xmm3, xmm8",
            "movdqa xmm8, xmm6",
            "pclmulqdq xmm8, xmm7, 0x11",
            "pxor xmm5, xmm8",
            "pshufd xmm8, xmm6, 0x4e",
            "pxor xmm8, xmm6",
            "pshufd xmm6, xmm7, 0x4e",
            "pxor xmm6, xmm7",
            "pclmulqdq xmm8, xmm6, 0x00",
            "pxor xmm4, xmm8",
            "add rdx, 16",
            "add r8, 16",
            "sub rax, 1",
            "jnz 3b",
            "4:",
            // Reduce the sum to the state.
            "pxor xmm4, xmm3",
            "pxor xmm4, xmm5",
            "pshufd xmm2, xmm3, 0x4e",
            "pclmulqdq xmm3, xmm1, 0x00",
            "pxor xmm4, xmm2",
            "pxor xmm4, xmm3",
            "pshufd xmm2, xmm4, 0x4e",
            "pclmulqdq xmm4, xmm1, 0x00",
            "pxor xmm2, xmm5",
            "pxor xmm2, xmm4",
            "test rcx, rcx",
            "jnz 2b",
            "pshufb xmm2, xmm0",
            "movdqu [rdi], xmm2",
            in("rdi") xi.as_mut_ptr(),
            in("rsi") powers.as_ptr(),
            inout("rdx") blocks.as_ptr() => _,
            inout("rcx") blocks.len() => _,
            out("rax") _,
            out("r8") _,
            out("r9") _,
            out("xmm0") _,
            out("xmm1") _,
            out("xmm2") _,
            out("xmm3") _,
            out("xmm4") _,
            out("xmm5") _,
            out("xmm6") _,
            out("xmm7") _,
            out("xmm8") _,
            out("xmm9") _,
            out("xmm10") _,
            out("xmm11") _,
            out("xmm12") _,
            out("xmm13") _,
            out("xmm14") _,
            out("xmm15") _,
            options(nostack),
        );
    }
}

#[derive(Clone)]
pub(crate) struct GhashTableAvx512 {
    /// rind's copies of BoringSSL's 512-bit kernels and GHASH, for long
    /// inputs, whose table also holds the PCLMULQDQ path's powers, for short
    /// ones.
    pub(crate) vaes: VaesKernel,
}

impl GhashTableAvx512 {
    pub(crate) fn new(h: u128, token: HaveAvx512ForAesGcm) -> Self {
        Self {
            vaes: VaesKernel::avx512(h, token),
        }
    }
}

pub(crate) struct Ghash<'a> {
    pub(crate) table: &'a GhashTable,
    /// The state, in GCM's byte order.
    pub(crate) current: [u8; 16],
}

impl<'a> Ghash<'a> {
    pub(crate) fn new(table: &'a GhashTable) -> Self {
        Self {
            table,
            current: [0; 16],
        }
    }

    /// Input `bytes` to the computation.
    ///
    /// `bytes` is zero-padded, if required.
    pub(crate) fn add(&mut self, bytes: &[u8]) {
        let (blocks, tail) = bytes.as_chunks::<16>();
        self.add_blocks(blocks);
        if !tail.is_empty() {
            self.add_blocks(&[load_partial(tail)]);
        }
    }

    /// Inputs GCM's last block: the bit lengths of the AAD and the message.
    pub(crate) fn add_lengths(&mut self, aad_len: usize, msg_len: usize) {
        let block = ((aad_len as u128 * 8) << 64) | (msg_len as u128 * 8);
        self.add_blocks(&[block.to_be_bytes()]);
    }

    /// The tag: the hash XORed with `mask`.
    pub(crate) fn tag(self, mask: &[u8; 16]) -> [u8; 16] {
        (u128::from_le_bytes(self.current) ^ u128::from_le_bytes(*mask)).to_le_bytes()
    }

    fn add_blocks(&mut self, blocks: &[[u8; 16]]) {
        let clmul = match self.table {
            GhashTable::Clmul(table) | GhashTable::Avx(table, _) => table.clmul(),
            GhashTable::VaesAvx2(vaes, _) => vaes.low_powers(),
            GhashTable::Avx512(avx512) => {
                let (bulk, rest) = blocks.split_at(blocks.len() & !15);
                if !bulk.is_empty() {
                    // SAFETY: `avx512` holds a 512-bit kernel, and `bulk`
                    // is a nonzero multiple of 16 blocks.
                    unsafe { avx512.vaes.hash_avx512(&mut self.current, bulk) };
                }
                return avx512.vaes.low_powers().ghash(&mut self.current, rest);
            }
            GhashTable::Ssse3(table) => return table.ghash(&mut self.current, blocks),
            GhashTable::Nohw(table) => return table.ghash(&mut self.current, blocks),
        };
        clmul.ghash(&mut self.current, blocks);
    }
}

/// Loads `bytes`, fewer than 16, zero-padded to a block that a 16-byte load
/// reads next.
#[inline]
pub(crate) fn load_partial(bytes: &[u8]) -> [u8; 16] {
    one_store(partial_block(bytes))
}

/// `bytes`, fewer than 16, zero-padded to a block, for arithmetic on its words.
///
/// It builds the block in registers from overlapping loads, branching on the
/// length alone. Copying to a zeroed block instead calls `memcpy`, whose
/// narrow stores then stall the block's 16-byte load, which nearly doubled a
/// short seal's time on Xeons under a partial-block AAD, such as QUIC's.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    clippy::unwrap_used,
    reason = "n < 16, and each arm reads only within its n bytes and shifts by under 64"
)]
#[inline]
pub(super) fn partial_block(bytes: &[u8]) -> [u8; 16] {
    let n = bytes.len();
    assert!(n < 16);
    let le64 = |i: usize| u64::from_le_bytes(bytes[i..i + 8].try_into().unwrap());
    let le32 = |i: usize| u64::from(u32::from_le_bytes(bytes[i..i + 4].try_into().unwrap()));
    let (lo, hi) = match n {
        // The second load ends at the last byte, overlapping the first, and
        // the shift drops what the first already holds.
        9.. => (le64(0), le64(n - 8) >> (8 * (16 - n))),
        4..=8 => (le32(0) | le32(n - 4) << (8 * (n - 4)), 0),
        1..=3 => {
            let byte = |i: usize| u64::from(bytes[i]) << (8 * i);
            (byte(0) | byte(n / 2) | byte(n - 1), 0)
        }
        0 => (0, 0),
    };
    join(lo, hi)
}

/// The block of words `lo` and `hi`, little-endian.
#[inline(always)]
fn join(lo: u64, hi: u64) -> [u8; 16] {
    (u128::from(hi) << 64 | u128::from(lo)).to_le_bytes()
}

/// XORs `keystream` into `tail`, fewer than 16 bytes, in general registers:
/// through a stored block, each step waits for the last one's store.
#[inline]
pub(super) fn xor_partial(tail: &mut [u8], keystream: &[u8; 16]) {
    let text = u128::from_le_bytes(partial_block(tail)) ^ u128::from_le_bytes(*keystream);
    store_partial(tail, text.to_le_bytes());
}

/// `block`, written by one full-width store where the compiler would write its
/// two words apart, so the 16-byte load that reads it does not stall.
#[inline]
pub(super) fn one_store(block: [u8; 16]) -> [u8; 16] {
    let block = u128::from_le_bytes(block);
    let mut out = [0; 16];
    store_block(&mut out, block as u64, (block >> 64) as u64);
    out
}

/// Writes `lo` and then `hi` to `out` by one store.
#[inline(always)]
fn store_block(out: &mut [u8; 16], lo: u64, hi: u64) {
    // SAFETY: every x86_64 CPU has SSE2, and the routine writes only the 16
    // bytes of `out`.
    unsafe { asm_call!(unsafe extern "sysv64" store_block_asm(out, lo, hi)) }
}

/// The code of [`store_block`].
#[unsafe(naked)]
unsafe extern "sysv64" fn store_block_asm(out: *mut [u8; 16], lo: u64, hi: u64) {
    core::arch::naked_asm!(
        "movq xmm0, rsi",
        "movq xmm1, rdx",
        "punpcklqdq xmm0, xmm1",
        "movdqu [rdi], xmm0",
        "ret",
    );
}

/// Stores the first `out.len()` bytes, fewer than 16, of `block`, without
/// `load_partial`'s `memcpy` either.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "n < 16, and each arm writes only within its n bytes and shifts by under 64"
)]
#[inline]
pub(crate) fn store_partial(out: &mut [u8], block: [u8; 16]) {
    let n = out.len();
    assert!(n < 16);
    let block = u128::from_le_bytes(block);
    let (lo, hi) = (block as u64, (block >> 64) as u64);
    match n {
        // Overlapping stores, as `load_partial`'s loads: the second ends at
        // the last byte and repeats what the first wrote.
        9.. => {
            out[..8].copy_from_slice(&lo.to_le_bytes());
            let last = lo >> (8 * (n - 8)) | hi << (8 * (16 - n));
            out[n - 8..].copy_from_slice(&last.to_le_bytes());
        }
        4..=8 => {
            out[..4].copy_from_slice(&(lo as u32).to_le_bytes());
            out[n - 4..].copy_from_slice(&((lo >> (8 * (n - 4))) as u32).to_le_bytes());
        }
        1..=3 => {
            out[0] = lo as u8;
            out[n / 2] = (lo >> (8 * (n / 2))) as u8;
            out[n - 1] = (lo >> (8 * (n - 1))) as u8;
        }
        0 => {}
    }
}

/// 1/x in the multiplies' bit order: R rotated left by one.
const GF128_X_INVERSE: u128 = 0xc2000000_00000000_00000000_00000001;

#[cfg(all(test, rind_abi_check, rind_std))]
#[test]
fn abi() {
    if HaveAesHardware::check().is_some() {
        // SAFETY: PCLMULQDQ and SSSE3 were checked above, and hash_blocks
        // receives nine blocks.
        unsafe {
            crate::low::abi::call!(unsafe key_powers, &mut [[0; 16]; 8]);
            crate::low::abi::call!(unsafe hash_blocks, &mut [0; 16], &[[0; 16]; 8], [[0; 16]; 9].as_slice());
        }
    }
}

#[cfg(test)]
#[path = "ghash_test.rs"]
mod test;
