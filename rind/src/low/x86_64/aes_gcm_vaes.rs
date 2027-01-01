// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! AES-GCM on VAES and VPCLMULQDQ, with BoringSSL's `aes-gcm-avx2-x86_64` and
//! `aes-gcm-avx512-x86_64` kernels: their key setups as
//! `admin/import-boringssl` imports them, and their update kernels as rind's
//! structured copies of BoringSSL's, written by `admin/aes-gcm-x86/generate`:
//! BoringSSL's instructions, laid out as the structured programs of
//! `proofs/verified-garbage/RindIsa/X86_64/AesGcmAvx2.lean` and
//! `AesGcmAvx512.lean`, whose bytes `admin/prove lean` checks. They find in
//! registers what BoringSSL's read from memory, so no branch depends on
//! memory: the GHASH accumulator 16 bytes past the counter block (`State`),
//! and the key's length as an argument, in place of the output's pointer,
//! which is the input's. The generator also cuts `gcm_hash_update_avx512`, a
//! GHASH without a cipher, from the AVX-512 kernels.
//!
//! As rind's Linux build emits them, the key setups,
//! `gcm_init_vpclmulqdq_avx2` and `_avx512`, are formally verified
//! (`proofs/Rind/X86_64/GcmInitAvx2.lean`, `GcmInitAvx512.lean`), and so are
//! the update copies: `proofs/Rind/X86_64/AesGcmAvx2Update.lean`
//! and `AesGcmAvx512Update.lean` prove that they cipher the buffer in place
//! from the counter block and hash it into the accumulator, and
//! `AesGcmAvx2Asm.lean` and `AesGcmAvx512Asm.lean` that they take the same
//! branches and addresses, and the AVX-512 ones the same masks, in fault-free
//! runs given the same key length, data length, and pointers, whatever the
//! key's bytes, counter, accumulator, and data. `VaesUpdateCall.lean` proves the
//! result of `cipher`'s calls from the update theorems, trusting only that Rust
//! makes the calls that `Generated/VaesUpdateLinked.lean` lists. All of them
//! encrypt and decrypt in place.

use super::aes::HwKey;
use super::cpu::{HaveAvx512ForAesGcm, HaveVaesAvx2ForAesGcm};
use super::ghash::{Clmul, Ghash, load_partial, one_store, store_partial};

/// Which kernel runs, decided once from the CPU's features.
#[derive(Clone, Copy)]
enum Width {
    /// 256-bit vectors, for VAES cores without AVX-512.
    Avx2(HaveVaesAvx2ForAesGcm),
    /// 512-bit vectors.
    Avx512(HaveAvx512ForAesGcm),
}

/// Powers of a GHASH key: BoringSSL's `u128 Htable[16]`, as its kernel lays
/// them out.
#[repr(C, align(64))]
#[derive(Clone)]
struct Htable([[u8; 16]; 16]);

/// A BoringSSL AES-GCM kernel, with the GHASH key it was made for.
#[derive(Clone)]
pub(crate) struct VaesKernel {
    htable: Htable,
    width: Width,
}

impl VaesKernel {
    /// The 256-bit kernel, for the GHASH key `h`.
    pub(crate) fn avx2(h: u128, token: HaveVaesAvx2ForAesGcm) -> Self {
        Self::new(h, Width::Avx2(token))
    }

    /// The 512-bit kernel, for the GHASH key `h`.
    pub(crate) fn avx512(h: u128, token: HaveAvx512ForAesGcm) -> Self {
        Self::new(h, Width::Avx512(token))
    }

    fn new(h: u128, width: Width) -> Self {
        let words = [(h >> 64) as u64, h as u64];
        let mut htable = Htable([[0; 16]; 16]);
        // SAFETY: `htable` is an `Htable` and `words` two words. The token
        // proves the CPU has the kernel's features.
        unsafe {
            match width {
                Width::Avx2(_) => init_avx2(&mut htable, &words),
                Width::Avx512(_) => init_avx512(&mut htable, &words),
            }
        }
        Self { htable, width }
    }

    /// H^8 down to H^1, which the PCLMULQDQ path multiplies by: the 256-bit
    /// kernel's first eight blocks, and the 512-bit kernel's last eight.
    pub(crate) fn low_powers(&self) -> Clmul<'_> {
        let [first, last] = self.halves();
        match self.width {
            Width::Avx2(_) => Clmul::new(first, self),
            Width::Avx512(_) => Clmul::new(last, self),
        }
    }

    /// The table's 16 blocks, eight to a half.
    #[expect(
        clippy::indexing_slicing,
        reason = "the fixed 16-block table has exactly two 8-block chunks"
    )]
    fn halves(&self) -> [&[[u8; 16]; 8]; 2] {
        let chunks = self.htable.0.as_chunks::<8>().0;
        [&chunks[0], &chunks[1]]
    }

    /// Folds `blocks` into the state `xi`, in GCM's byte order.
    ///
    /// # Safety
    ///
    /// The kernel must be a 512-bit one, and `blocks.len()` a nonzero multiple
    /// of 16: the routine loads 16 blocks before it tests the count.
    pub(super) unsafe fn hash_avx512(&self, xi: &mut [u8; 16], blocks: &[[u8; 16]]) {
        // SAFETY: the kernel's token proves the CPU has the routine's
        // features, and the caller guarantees the block count.
        unsafe { hash_update_avx512(xi, &self.htable, blocks) }
    }

    /// Encrypts (if `ENC`) or decrypts `inout` in place, from the counter
    /// block after `y0`, folding the ciphertext into `ghash`.
    pub(crate) fn cipher<const ENC: bool>(
        &self,
        key: &HwKey,
        y0: &[u8; 16],
        ghash: &mut Ghash<'_>,
        inout: &mut [u8],
    ) {
        // The AVX2 kernels take only whole blocks, so a partial last one is
        // done here; the AVX-512 kernels mask it.
        let bulk = match self.width {
            Width::Avx2(_) => inout.len() & !15,
            Width::Avx512(_) => inout.len(),
        };
        let (bulk, partial) = inout.split_at_mut(bulk);
        let mut state = State([add_to_counter(y0, 1), ghash.current]);

        if !bulk.is_empty() {
            // SAFETY: `inout` is `len` readable and writable bytes, which the
            // kernels support in place, `aes_key` is an `AES_KEY` of a
            // `key.key_len()`-byte key, whose last round key the kernels find
            // from that length, and the token proves the CPU has the kernel's
            // features. `len` is a multiple of 16 for the AVX2 kernels.
            unsafe {
                match (self.width, ENC) {
                    (Width::Avx2(_), true) => update_enc_avx2(bulk, key, &mut state, &self.htable),
                    (Width::Avx2(_), false) => update_dec_avx2(bulk, key, &mut state, &self.htable),
                    (Width::Avx512(_), true) => {
                        update_enc_avx512(bulk, key, &mut state, &self.htable)
                    }
                    (Width::Avx512(_), false) => {
                        update_dec_avx512(bulk, key, &mut state, &self.htable)
                    }
                }
            }
            ghash.current = state.0[1];
        }

        if !partial.is_empty() {
            // The kernel took `bulk.len() / 16` counter blocks, modulo 2^32
            // as GCM increments them. The first is read back from `state`:
            // carried across the call in a register instead, it cost a
            // 1350-byte seal 1.5% on Arrow Lake.
            let ivec = &state.0[0];
            let keystream = key.encrypt_block(&add_to_counter(ivec, (bulk.len() / 16) as u32));
            if !ENC {
                ghash.add(partial);
            }
            let text = u128::from_le_bytes(load_partial(partial));
            let text = text ^ u128::from_le_bytes(keystream);
            store_partial(partial, text.to_le_bytes());
            if ENC {
                ghash.add(partial);
            }
        }
    }
}

#[inline(always)]
unsafe fn init_avx2(htable: &mut Htable, h: &[u64; 2]) {
    // SAFETY: The caller guarantees the initializer's CPU features. The
    // table and the two input words are disjoint.
    unsafe { asm_call!(unsafe extern "sysv64" gcm_init_vpclmulqdq_avx2(htable, h)) }
}

#[inline(always)]
unsafe fn init_avx512(htable: &mut Htable, h: &[u64; 2]) {
    // SAFETY: The caller guarantees the initializer's CPU features. The
    // table and the two input words are disjoint.
    unsafe { asm_call!(unsafe extern "sysv64" gcm_init_vpclmulqdq_avx512(htable, h)) }
}

#[inline(always)]
unsafe fn update_enc_avx2(inout: &mut [u8], key: &HwKey, state: &mut State, htable: &Htable) {
    // SAFETY: The caller guarantees the update kernel's CPU features
    // and block count. The slice permits in-place updates.
    unsafe {
        asm_call!(unsafe extern "sysv64" aes_gcm_enc_update_vaes_avx2(
            inout.as_mut_ptr(), key.key_len(), inout.len(), key.as_aes_key(), state, htable,
        ))
    }
}

#[inline(always)]
unsafe fn update_dec_avx2(inout: &mut [u8], key: &HwKey, state: &mut State, htable: &Htable) {
    // SAFETY: The caller guarantees the update kernel's CPU features
    // and block count. The slice permits in-place updates.
    unsafe {
        asm_call!(unsafe extern "sysv64" aes_gcm_dec_update_vaes_avx2(
            inout.as_mut_ptr(), key.key_len(), inout.len(), key.as_aes_key(), state, htable,
        ))
    }
}

#[inline(always)]
unsafe fn update_enc_avx512(inout: &mut [u8], key: &HwKey, state: &mut State, htable: &Htable) {
    // SAFETY: The caller guarantees the update kernel's CPU features
    // and block count. The slice permits in-place updates.
    unsafe {
        asm_call!(unsafe extern "sysv64" aes_gcm_enc_update_vaes_avx512(
            inout.as_mut_ptr(), key.key_len(), inout.len(), key.as_aes_key(), state, htable,
        ))
    }
}

#[inline(always)]
unsafe fn update_dec_avx512(inout: &mut [u8], key: &HwKey, state: &mut State, htable: &Htable) {
    // SAFETY: The caller guarantees the update kernel's CPU features
    // and block count. The slice permits in-place updates.
    unsafe {
        asm_call!(unsafe extern "sysv64" aes_gcm_dec_update_vaes_avx512(
            inout.as_mut_ptr(), key.key_len(), inout.len(), key.as_aes_key(), state, htable,
        ))
    }
}

#[inline(always)]
unsafe fn hash_update_avx512(xi: &mut [u8; 16], htable: &Htable, blocks: &[[u8; 16]]) {
    // SAFETY: The caller guarantees the routine's CPU features and block
    // count. It only reads the table and the blocks.
    unsafe {
        asm_call!(unsafe extern "sysv64" gcm_hash_update_avx512(
            xi, htable, blocks.as_ptr(), blocks.len(),
        ))
    }
}

/// The update kernels' counter block, then their GHASH accumulator, which
/// they read 16 bytes past the counter block.
#[repr(C)]
struct State([[u8; 16]; 2]);

/// `block` with `n` added to the big-endian 32-bit counter in its last four
/// bytes, in one store, so the kernel's 16-byte load of it is forwarded.
fn add_to_counter(block: &[u8; 16], n: u32) -> [u8; 16] {
    let [.., a, b, c, d] = *block;
    let ctr = u32::from_be_bytes([a, b, c, d]).wrapping_add(n);
    let rest = u128::from_be_bytes(*block) >> 32 << 32;
    one_store((rest | u128::from(ctr)).to_be_bytes())
}

/// A table the kernels load, aligned so no load splits a cache line.
#[repr(C, align(64))]
struct Table<const N: usize>([u64; N]);

static AVX2_BSWAP_MASK: Table<2> = Table(include!("boringssl/aes-gcm-avx2-x86_64.bswap_mask.rs"));
static AVX2_GFPOLY: Table<2> = Table(include!("boringssl/aes-gcm-avx2-x86_64.gfpoly.rs"));
static AVX2_GFPOLY_AND_INTERNAL_CARRYBIT: Table<2> = Table(include!(
    "boringssl/aes-gcm-avx2-x86_64.gfpoly_and_internal_carrybit.rs"
));
static AVX2_CTR_PATTERN: Table<4> = Table(include!("boringssl/aes-gcm-avx2-x86_64.ctr_pattern.rs"));
static AVX2_INC_2BLOCKS: Table<4> = Table(include!("boringssl/aes-gcm-avx2-x86_64.inc_2blocks.rs"));

static AVX512_BSWAP_MASK: Table<2> =
    Table(include!("boringssl/aes-gcm-avx512-x86_64.bswap_mask.rs"));
static AVX512_GFPOLY: Table<2> = Table(include!("boringssl/aes-gcm-avx512-x86_64.gfpoly.rs"));
static AVX512_GFPOLY_AND_INTERNAL_CARRYBIT: Table<2> = Table(include!(
    "boringssl/aes-gcm-avx512-x86_64.gfpoly_and_internal_carrybit.rs"
));
static AVX512_CTR_PATTERN: Table<8> =
    Table(include!("boringssl/aes-gcm-avx512-x86_64.ctr_pattern.rs"));
static AVX512_INC_4BLOCKS: Table<2> =
    Table(include!("boringssl/aes-gcm-avx512-x86_64.inc_4blocks.rs"));

/// Declares a kernel as a naked function over its text in `$dir`, binding each
/// table it loads.
///
/// They take the System V ABI on every OS, since their text is BoringSSL's ELF
/// and Mach-O flavors, or rind's copies written from the ELF one, which read
/// their arguments from its registers.
macro_rules! kernel {
    (fn $name:ident($($arg:ident: $ty:ty),* $(,)?) in $dir:literal $(, $section:literal)?; $($op:ident = $table:ident),* $(,)?) => {
        #[unsafe(naked)]
        $(#[cfg_attr(target_vendor = "apple", unsafe(link_section = $section))])?
        unsafe extern "sysv64" fn $name($($arg: $ty),*) {
            #[cfg(not(target_vendor = "apple"))]
            core::arch::naked_asm!(
                include_str!(concat!($dir, "/", stringify!($name), ".linux.s")),
                $($op = sym $table,)*
                options(att_syntax),
            );
            #[cfg(target_vendor = "apple")]
            core::arch::naked_asm!(
                include_str!(concat!($dir, "/", stringify!($name), ".apple.s")),
                $($op = sym $table,)*
                options(att_syntax),
            );
        }
    };
}

kernel! {
    fn gcm_init_vpclmulqdq_avx2(htable: *mut Htable, h: *const [u64; 2]) in "boringssl";
    gfpoly = AVX2_GFPOLY,
    gfpoly_and_internal_carrybit = AVX2_GFPOLY_AND_INTERNAL_CARRYBIT,
}
kernel! {
    fn aes_gcm_enc_update_vaes_avx2(
        inout: *mut u8,
        key_len: usize,
        len: usize,
        key: *const u8,
        state: *mut State,
        htable: *const Htable,
    ) in "aes_gcm_vaes", "__TEXT,__text_vaes_enc";
    bswap_mask = AVX2_BSWAP_MASK,
    ctr_pattern = AVX2_CTR_PATTERN,
    gfpoly = AVX2_GFPOLY,
    inc_2blocks = AVX2_INC_2BLOCKS,
}
kernel! {
    fn aes_gcm_dec_update_vaes_avx2(
        inout: *mut u8,
        key_len: usize,
        len: usize,
        key: *const u8,
        state: *mut State,
        htable: *const Htable,
    ) in "aes_gcm_vaes", "__TEXT,__text_vaes_dec";
    bswap_mask = AVX2_BSWAP_MASK,
    ctr_pattern = AVX2_CTR_PATTERN,
    gfpoly = AVX2_GFPOLY,
    inc_2blocks = AVX2_INC_2BLOCKS,
}

kernel! {
    fn gcm_init_vpclmulqdq_avx512(htable: *mut Htable, h: *const [u64; 2]) in "boringssl";
    gfpoly = AVX512_GFPOLY,
    gfpoly_and_internal_carrybit = AVX512_GFPOLY_AND_INTERNAL_CARRYBIT,
}
kernel! {
    fn aes_gcm_enc_update_vaes_avx512(
        inout: *mut u8,
        key_len: usize,
        len: usize,
        key: *const u8,
        state: *mut State,
        htable: *const Htable,
    ) in "aes_gcm_vaes";
    bswap_mask = AVX512_BSWAP_MASK,
    ctr_pattern = AVX512_CTR_PATTERN,
    gfpoly = AVX512_GFPOLY,
    inc_4blocks = AVX512_INC_4BLOCKS,
}
kernel! {
    fn aes_gcm_dec_update_vaes_avx512(
        inout: *mut u8,
        key_len: usize,
        len: usize,
        key: *const u8,
        state: *mut State,
        htable: *const Htable,
    ) in "aes_gcm_vaes";
    bswap_mask = AVX512_BSWAP_MASK,
    ctr_pattern = AVX512_CTR_PATTERN,
    gfpoly = AVX512_GFPOLY,
    inc_4blocks = AVX512_INC_4BLOCKS,
}
kernel! {
    fn gcm_hash_update_avx512(
        xi: *mut [u8; 16],
        htable: *const Htable,
        blocks: *const [u8; 16],
        len: usize,
    ) in "aes_gcm_vaes", "__TEXT,__text_vaes_hash";
    bswap_mask = AVX512_BSWAP_MASK,
    gfpoly = AVX512_GFPOLY,
}
