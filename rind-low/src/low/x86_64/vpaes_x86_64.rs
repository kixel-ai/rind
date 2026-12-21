// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! AES on SSSE3 alone, using aws-lc's `vpaes-x86_64` routines, for CPUs
//! missing any of AES-NI, PCLMULQDQ or SSE4.1.
//!
//! The assembly is aws-lc's, imported by `admin/import-aws-lc`. Its S-box is
//! Mike Hamburg's vector permutation AES, which computes with `pshufb` lookups
//! into registers, never memory, so its timing is independent of the key and
//! data. The Lean proofs in `proofs/Rind/X86_64/Vpaes*.lean` cover both
//! schedules, block encryption and decryption, CTR32, CBC and the assembly's
//! branch and address traces.

use super::cpu::HaveSsse3;
use crate::low;

/// An expanded AES-128, AES-192, or AES-256 encryption key, in vpaes's own format:
/// aws-lc's `AES_KEY`.
#[repr(C, align(16))]
#[derive(Clone)]
pub struct VpaesKey {
    rd_key: [u32; 60],
    rounds: u32,
}

impl VpaesKey {
    /// Expands a 16-, 24-, or 32-byte key.
    pub fn new(key: &[u8], _: HaveSsse3) -> Self {
        let mut r = Self {
            rd_key: [0; 60],
            rounds: 0,
        };
        // SAFETY: `key` holds `key_bits(key) / 8` bytes and `r` is an
        // `AES_KEY`. The token proves SSSE3 support.
        let ret = unsafe { set_encrypt_key_asm(key, key_bits(key), &mut r) };
        // aws-lc's always succeeds.
        assert_eq!(ret, 0);
        r
    }

    /// The key's length in bytes, from the `nbits / 32 + 5` rounds that
    /// `vpaes_set_encrypt_key` stores.
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "a 128-, 192-, or 256-bit key stores 9, 11, or 13 rounds"
    )]
    pub fn key_len(&self) -> usize {
        (self.rounds as usize - 5) * 4
    }

    /// Encrypts one block.
    #[must_use]
    pub fn encrypt_block(&self, block: &[u8; 16]) -> [u8; 16] {
        let mut out = [0u8; 16];
        // SAFETY: `block` is one readable block and `out` one writable one,
        // and `self` an expanded key, which only a `HaveSsse3` token builds.
        unsafe { encrypt_asm(self, block, &mut out) };
        out
    }

    /// XORs counter-mode keystream into whole blocks.
    ///
    /// The counter blocks are `ivec`, then `ivec` with its last four bytes,
    /// a big-endian counter, incremented with 32-bit wrapping.
    pub fn ctr32(&self, ivec: &[u8; 16], inout: &mut [[u8; 16]]) {
        // SAFETY: `inout` is `inout.len()` readable and writable blocks, which
        // aws-lc allows to alias, and `self` an expanded key, which only a
        // `HaveSsse3` token builds. The routine returns at once for zero
        // blocks.
        unsafe { ctr32_asm(self, ivec, inout) }
    }

    /// Encrypts whole blocks in place in CBC mode, the first chained from
    /// `iv`.
    pub fn cbc_encrypt(&self, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
        // SAFETY: as for `ctr32`; the routine returns at once for zero bytes.
        unsafe { cbc(blocks, self, iv, 1) }
    }
}

// Not `Zeroable`: only a `HaveSsse3` token builds one, and zero rounds would
// run the assembly's round loop past the key.
impl Drop for VpaesKey {
    fn drop(&mut self) {
        // SAFETY: all-zero bytes are a valid key, which nothing drops, and
        // this is its drop.
        unsafe { low::zeroise_dying(self) };
    }
}

/// An expanded AES-128, AES-192, or AES-256 decryption key, in vpaes's own format:
/// aws-lc's `AES_KEY`.
#[repr(C, align(16))]
pub struct VpaesDecKey {
    rd_key: [u32; 60],
    rounds: u32,
}

impl VpaesDecKey {
    /// Expands a 16-, 24-, or 32-byte key.
    pub fn new(key: &[u8], _: HaveSsse3) -> Self {
        let mut r = Self {
            rd_key: [0; 60],
            rounds: 0,
        };
        // SAFETY: `key` holds `key_bits(key) / 8` bytes and `r` is an
        // `AES_KEY`. The token proves SSSE3 support.
        let ret = unsafe { set_decrypt_key_asm(key, key_bits(key), &mut r) };
        // aws-lc's always succeeds.
        assert_eq!(ret, 0);
        r
    }

    /// Decrypts one block in place.
    pub fn decrypt_block(&self, inout: &mut [u8; 16]) {
        // SAFETY: `inout` is one readable and writable block, which aws-lc
        // allows to alias, and `self` an expanded decryption key, which only a
        // `HaveSsse3` token builds.
        unsafe { decrypt_asm(self, inout) }
    }

    /// Decrypts whole blocks in place in CBC mode, the first chained from
    /// `iv`.
    pub fn cbc_decrypt(&self, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
        // SAFETY: as for `decrypt_block`, over `blocks.len()` blocks; the
        // routine returns at once for zero bytes.
        unsafe { cbc(blocks, self, iv, 0) }
    }
}

// Not `Zeroable`, as for `VpaesKey`.
impl Drop for VpaesDecKey {
    fn drop(&mut self) {
        // SAFETY: as for `VpaesKey`.
        unsafe { low::zeroise_dying(self) };
    }
}

#[inline(always)]
unsafe fn set_encrypt_key_asm(key: &[u8], bits: u32, out: &mut VpaesKey) -> i32 {
    // SAFETY: the caller checked the key length and SSSE3. The output is a full schedule.
    unsafe { asm_call!(unsafe extern "sysv64" vpaes_set_encrypt_key(key.as_ptr(), bits, out)) }
}

#[inline(always)]
unsafe fn set_decrypt_key_asm(key: &[u8], bits: u32, out: &mut VpaesDecKey) -> i32 {
    // SAFETY: the caller checked the key length and SSSE3. The output is a full schedule.
    unsafe { asm_call!(unsafe extern "sysv64" vpaes_set_decrypt_key(key.as_ptr(), bits, out)) }
}

#[inline(always)]
unsafe fn encrypt_asm(key: &VpaesKey, block: &[u8; 16], out: &mut [u8; 16]) {
    // SAFETY: both buffers hold one block and the caller supplies an SSSE3 schedule.
    unsafe {
        asm_call!(unsafe extern "sysv64" vpaes_encrypt(block.as_ptr(), out.as_mut_ptr(), key))
    }
}

#[inline(always)]
unsafe fn decrypt_asm(key: &VpaesDecKey, inout: &mut [u8; 16]) {
    let io = inout.as_mut_ptr();
    // SAFETY: the assembly accepts an in-place block and the caller supplies an SSSE3 schedule.
    unsafe { asm_call!(unsafe extern "sysv64" vpaes_decrypt(io, io, key)) }
}

#[inline(always)]
unsafe fn ctr32_asm(key: &VpaesKey, ivec: &[u8; 16], inout: &mut [[u8; 16]]) {
    let io = inout.as_mut_ptr().cast::<u8>();
    // SAFETY: the assembly accepts in-place blocks and the caller supplies an SSSE3 schedule.
    unsafe {
        asm_call!(unsafe extern "sysv64" vpaes_ctr32_encrypt_blocks(
            io,
            io,
            inout.len(),
            key,
            ivec,
        ))
    }
}

/// Runs `vpaes_cbc_encrypt` over `blocks` in place, encrypting under a
/// [`VpaesKey`] if `enc` is 1 or decrypting under a [`VpaesDecKey`] if 0.
///
/// # Safety
///
/// `key` must be that key, which only a `HaveSsse3` token builds.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "blocks is in memory, so its 16 * len bytes fit in usize"
)]
unsafe fn cbc<K>(blocks: &mut [[u8; 16]], key: &K, iv: &[u8; 16], enc: i32) {
    // The routine leaves the next IV here; CBC callers here start afresh.
    let mut ivec = *iv;
    // SAFETY: the caller supplies the matching schedule. Each block holds 16 bytes.
    unsafe { cbc_asm(blocks, 16 * blocks.len(), key, &mut ivec, enc) };
}

#[inline(always)]
unsafe fn cbc_asm<K>(
    blocks: &mut [[u8; 16]],
    bytes: usize,
    key: &K,
    ivec: &mut [u8; 16],
    enc: i32,
) {
    let io = blocks.as_mut_ptr().cast::<u8>();
    // SAFETY: `blocks` is `16 * blocks.len()` readable and writable bytes,
    // which aws-lc allows to alias, and the caller vouches for `key`.
    unsafe {
        asm_call!(unsafe extern "sysv64" vpaes_cbc_encrypt(
            io,
            io,
            bytes,
            (key as *const K).cast(),
            ivec,
            enc,
        ))
    }
}

/// `key`'s length in bits, which vpaes's key schedules take.
fn key_bits(key: &[u8]) -> u32 {
    match key.len() {
        16 => 128,
        24 => 192,
        32 => 256,
        _ => unreachable!("callers check the AES key length"),
    }
}

/// aws-lc's `_vpaes_consts`, as aligned as aws-lc places it: the routines
/// load it with `movdqa`.
#[repr(C, align(64))]
struct Consts([u64; 104]);

static VPAES_CONSTS: Consts = Consts(include!("aws_lc/vpaes-x86_64.vpaes_consts.rs"));

/// Defines a naked function running an imported routine, which reaches its
/// table and helpers through the `sym` operands listed. Each takes the System
/// V ABI on every OS, since its text is aws-lc's ELF and Mach-O flavors.
// Internal .p2align directives must pad by the same amount as on ELF.
// A dedicated Mach-O section keeps the entry at the section's alignment.
macro_rules! vpaes_routine {
    ($($section:literal,)? $name:ident($($arg:ident: $ty:ty),*) $(-> $ret:ty)? { $($op:ident = $sym:ident),* }) => {
        #[unsafe(naked)]
        $(#[cfg_attr(target_vendor = "apple", unsafe(link_section = $section))])?
        unsafe extern "sysv64" fn $name($($arg: $ty),*) $(-> $ret)? {
            #[cfg(not(target_vendor = "apple"))]
            core::arch::naked_asm!(
                include_str!(concat!("aws_lc/", stringify!($name), ".linux.s"))
                $(, $op = sym $sym)*,
                options(att_syntax),
            );
            #[cfg(target_vendor = "apple")]
            core::arch::naked_asm!(
                include_str!(concat!("aws_lc/", stringify!($name), ".apple.s"))
                $(, $op = sym $sym)*,
                options(att_syntax),
            );
        }
    };
}

vpaes_routine!(vpaes_set_encrypt_key(user_key: *const u8, bits: u32, key: *mut VpaesKey) -> i32 {
    vpaes_schedule_core = vpaes_schedule_core
});
vpaes_routine!(vpaes_set_decrypt_key(user_key: *const u8, bits: u32, key: *mut VpaesDecKey) -> i32 {
    vpaes_schedule_core = vpaes_schedule_core
});
vpaes_routine!(vpaes_encrypt(input: *const u8, output: *mut u8, key: *const VpaesKey) {
    vpaes_preheat = vpaes_preheat,
    vpaes_encrypt_core = vpaes_encrypt_core
});
vpaes_routine!(vpaes_decrypt(input: *const u8, output: *mut u8, key: *const VpaesDecKey) {
    vpaes_preheat = vpaes_preheat,
    vpaes_decrypt_core = vpaes_decrypt_core
});
vpaes_routine!(vpaes_ctr32_encrypt_blocks(
    input: *const u8,
    output: *mut u8,
    blocks: usize,
    key: *const VpaesKey,
    ivec: *const [u8; 16]
) {
    vpaes_consts = VPAES_CONSTS,
    vpaes_preheat = vpaes_preheat,
    vpaes_encrypt_core = vpaes_encrypt_core,
    vpaes_encrypt_core_2x = vpaes_encrypt_core_2x
});

vpaes_routine!("__TEXT,__text_vp_cbc", vpaes_cbc_encrypt(
    input: *const u8,
    output: *mut u8,
    len: usize,
    key: *const u8,
    ivec: *mut [u8; 16],
    enc: i32
) {
    vpaes_preheat = vpaes_preheat,
    vpaes_encrypt_core = vpaes_encrypt_core,
    vpaes_decrypt_core = vpaes_decrypt_core
});

// The routines' helpers, which pass their arguments in registers of their
// own choosing rather than by the C ABI, so only the routines call them.
vpaes_routine!(vpaes_preheat() { vpaes_consts = VPAES_CONSTS });
vpaes_routine!("__TEXT,__text_vp_enc", vpaes_encrypt_core() { vpaes_consts = VPAES_CONSTS });
vpaes_routine!("__TEXT,__text_vp_enc2", vpaes_encrypt_core_2x() { vpaes_consts = VPAES_CONSTS });
vpaes_routine!("__TEXT,__text_vp_dec", vpaes_decrypt_core() { vpaes_consts = VPAES_CONSTS });
vpaes_routine!("__TEXT,__text_vp_key", vpaes_schedule_core() {
    vpaes_consts = VPAES_CONSTS,
    vpaes_preheat = vpaes_preheat,
    vpaes_schedule_192_smear = vpaes_schedule_192_smear,
    vpaes_schedule_round = vpaes_schedule_round,
    vpaes_schedule_low_round = vpaes_schedule_low_round,
    vpaes_schedule_transform = vpaes_schedule_transform,
    vpaes_schedule_mangle = vpaes_schedule_mangle
});
vpaes_routine!(vpaes_schedule_192_smear() {});
vpaes_routine!(vpaes_schedule_round() { vpaes_consts = VPAES_CONSTS });
vpaes_routine!(vpaes_schedule_low_round() { vpaes_consts = VPAES_CONSTS });
vpaes_routine!(vpaes_schedule_transform() {});
vpaes_routine!("__TEXT,__text_vp_mgl", vpaes_schedule_mangle() { vpaes_consts = VPAES_CONSTS });
