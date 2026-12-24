// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! AES-GCM on AVX-512, VAES, and VPCLMULQDQ with pyca/verified-garbage's
//! `vg_aes_gcm_{seal_contiguous,open}_prepared_vaes_vpclmul_avx512`, imported by
//! `admin/import-vg`, for the CPUs and lengths where they are faster than
//! rind's copies of BoringSSL's 512-bit kernels.

use super::aes::HwKey;
use super::cpu::HaveAvx512ForVgAesGcm;
use super::vg::vg_aes_gcm_open_prepared_vaes_vpclmul_avx512::vg_aes_gcm_open_prepared_vaes_vpclmul_avx512;
use super::vg::vg_aes_gcm_prepare_vpclmul_avx512::vg_aes_gcm_prepare_vpclmul_avx512;
use super::vg::vg_aes_gcm_seal_contiguous_prepared_vaes_vpclmul_avx512::vg_aes_gcm_seal_contiguous_prepared_vaes_vpclmul_avx512;
use crate::low;
use crate::low::generic::lazy_box::LazyBox;

/// VG's key context for one AES key, made on the first message long enough
/// to run VG's code: preparing it costs more than the rest of the key's
/// setup, which QUIC runs for every connection, and most keys never see such
/// a message.
///
/// All-zero bytes are the empty cell, so the key's whole-value wipe, after
/// [`Self::wipe`] has wiped and freed the context, leaves one. A wipe that
/// skips this cell's drop must call [`Self::wipe`] first, or it leaks the
/// context unwiped: see `GhashTable::release`. The context lives on the heap,
/// not in the key, because 1 KB more to move and wipe took every key's setup
/// and drop from about 80 ns to 105 ns on Zen 5.
pub(crate) struct LazyVgKey {
    ctx: LazyBox<VgKey>,
    token: HaveAvx512ForVgAesGcm,
}

impl LazyVgKey {
    /// An empty cell, on any CPU VG's AES-GCM runs on.
    pub(crate) fn with(token: HaveAvx512ForVgAesGcm) -> Self {
        Self {
            ctx: LazyBox::empty(),
            token,
        }
    }

    /// The context for `key`, the key this cell was made for, making it if
    /// no call has.
    pub(crate) fn get(&self, key: &HwKey) -> &VgKey {
        match self.ctx.get() {
            Some(ctx) => ctx,
            None => self.init(key),
        }
    }

    /// Two threads may race to make the context: the first one published
    /// wins, and the other wipes and frees its own.
    #[cold]
    #[inline(never)]
    fn init(&self, key: &HwKey) -> &VgKey {
        self.ctx.publish(VgKey::new(key, self.token))
    }

    /// Wipes and frees the context, if any, leaving the cell empty.
    pub(crate) fn wipe(&mut self) {
        self.ctx.clear();
    }
}

/// A copy of the context, if one was made, in a block of the clone's own:
/// a bitwise copy would share the block, which each cell's drop frees.
impl Clone for LazyVgKey {
    fn clone(&self) -> Self {
        let ctx = match self.ctx.get() {
            Some(ctx) => LazyBox::full(ctx.clone()),
            None => LazyBox::empty(),
        };
        Self {
            ctx,
            token: self.token,
        }
    }
}

/// VG's prepared key context for one AES key: its key schedule, H, and 48
/// powers of H (`VG.Spec.Gcm.PreparedRepr`). Aligned to a cache line, as
/// VG's own key is, so no read of the powers splits one.
#[repr(C, align(64))]
pub(crate) struct VgKey {
    ctx: [u64; 129],
    rounds: usize,
    _token: HaveAvx512ForVgAesGcm,
}

// SAFETY: all-zero is the context of no key, which nothing reads, and the token is
// zero-sized.
unsafe impl low::Zeroable for VgKey {}

impl Drop for VgKey {
    fn drop(&mut self) {
        low::zeroise_value(self);
    }
}

// Written out, since Aeneas would leave a derived one's token clone opaque.
impl Clone for VgKey {
    fn clone(&self) -> Self {
        Self {
            ctx: self.ctx,
            rounds: self.rounds,
            _token: self._token,
        }
    }
}

impl VgKey {
    /// The context for `key`.
    // Aeneas translates no loop over zipped iterators.
    #[allow(
        clippy::needless_range_loop,
        reason = "Aeneas translates the loop only over a range"
    )]
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "i < middle.len(), at most 13"
    )]
    fn new(key: &HwKey, token: HaveAvx512ForVgAesGcm) -> Self {
        // VG's key context of `vg_aes_gcm_init` (`VG.Spec.Gcm.KeyRepr`): the
        // FIPS 197 key schedule, which rind's AES-NI round keys are, from
        // byte 0, and the hash subkey H, the zero block's encryption, at
        // bytes 240 to 255.
        let mut ctx = [0u64; 129];
        let (first, middle, last) = key.round_keys();
        let rounds = middle.len() + 1;
        set_block(&mut ctx, 0, &first);
        for i in 0..middle.len() {
            set_block(&mut ctx, i + 1, &middle[i]);
        }
        set_block(&mut ctx, rounds, &last);
        set_block(&mut ctx, 15, &key.encrypt_block(&[0; 16]));
        // SAFETY: `ctx` is 1032 readable and writable bytes, a key context
        // of `vg_aes_gcm_init` in its first 256, and overlaps nothing on the
        // stack; the token proves the CPU has SSSE3, PCLMULQDQ, AVX, AVX2,
        // VPCLMULQDQ, and AVX-512 F.
        unsafe { prepare(&mut ctx) };
        Self {
            ctx,
            rounds,
            _token: token,
        }
    }

    /// Encrypts `inout` in place under `nonce`, and returns its tag over
    /// `aad` and the ciphertext.
    pub(crate) fn seal(&self, nonce: &[u8; 12], aad: &[u8], inout: &mut [u8]) -> [u8; 16] {
        let mut tag = [0u8; 16];
        // SAFETY: `self.ctx` is a prepared key context for `self.rounds`
        // rounds, 10, 12, or 14 (`new`). Source and destination are identical.
        // The other pointers span distinct objects of the lengths the
        // routine reads or writes. No object overlaps the stack below the
        // return address or wraps the address space. The token proves SSSE3,
        // PCLMULQDQ, AVX, AVX2, AVX-512 F and BW, VAES, VPCLMULQDQ, and
        // AES-NI.
        unsafe { seal_call(&self.ctx, self.rounds, nonce, aad, inout, &mut tag) };
        tag
    }

    /// Decrypts `inout` in place under `nonce` if `tag` is its tag over
    /// `aad` and the ciphertext, and returns whether it is, a secret. If not,
    /// `inout` keeps the ciphertext.
    ///
    /// VG's routine decrypts only once the tag matches, so it branches on the
    /// result: its contract (`VG.Spec.Gcm`'s `openLeak`) lets it reveal
    /// whether the open authenticated, as its ChaCha20-Poly1305's does, and
    /// `mid::aes_gcm` declassifies and branches on that result anyway.
    pub(crate) fn open(
        &self,
        nonce: &[u8; 12],
        aad: &[u8],
        inout: &mut [u8],
        tag: &[u8; 16],
    ) -> bool {
        // SAFETY: as in `seal`, with `tag` 16 readable bytes.
        let valid = unsafe { open_call(&self.ctx, self.rounds, nonce, aad, inout, tag) };
        valid == 1
    }
}

/// Writes `block` over the context's bytes `16 * i` to `16 * i + 15`.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "callers pass i <= 15, so 2 * i + 1 < 129"
)]
#[inline(always)]
fn set_block(ctx: &mut [u64; 129], i: usize, block: &[u8; 16]) {
    let block = u128::from_le_bytes(*block);
    ctx[2 * i] = block as u64;
    ctx[2 * i + 1] = (block >> 64) as u64;
}

#[inline(always)]
unsafe fn prepare(ctx: &mut [u64; 129]) {
    // SAFETY: The caller supplies a valid key context and CPU features.
    // The references bound all buffers passed to assembly.
    unsafe { asm_call!(unsafe extern "sysv64" vg_aes_gcm_prepare_vpclmul_avx512(ctx)) }
}

#[inline(always)]
unsafe fn seal_call(
    ctx: &[u64; 129],
    rounds: usize,
    nonce: &[u8; 12],
    aad: &[u8],
    data: &mut [u8],
    tag: &mut [u8; 16],
) {
    // SAFETY: The caller supplies a valid key context and CPU features.
    // The references bound all buffers passed to assembly.
    unsafe {
        asm_call!(unsafe extern "sysv64" vg_aes_gcm_seal_contiguous_prepared_vaes_vpclmul_avx512(ctx, rounds, nonce.as_ptr(), nonce.len(), aad.as_ptr(), aad.len(), data.as_mut_ptr(), data.as_mut_ptr(), data.len(), tag))
    }
}

#[inline(always)]
unsafe fn open_call(
    ctx: &[u64; 129],
    rounds: usize,
    nonce: &[u8; 12],
    aad: &[u8],
    data: &mut [u8],
    tag: &[u8; 16],
) -> u32 {
    // SAFETY: The caller supplies a valid key context and CPU features.
    // The references bound all buffers passed to assembly.
    unsafe {
        asm_call!(unsafe extern "sysv64" vg_aes_gcm_open_prepared_vaes_vpclmul_avx512(ctx, rounds, nonce.as_ptr(), nonce.len(), aad.as_ptr(), aad.len(), data.as_mut_ptr(), data.len(), tag.as_ptr(), tag.len()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::low::x86_64::aes::AesKey;
    use crate::low::x86_64::cpu::HaveAvx512ForAesGcm;

    // A thread that loses the race to make the context frees its own and
    // returns the winner's, which every later call returns too.
    #[test]
    fn loser_returns_the_winners_context() {
        let Some(token) = HaveAvx512ForAesGcm::check() else {
            return;
        };
        let key = AesKey::new(&[7; 16]);
        let AesKey::Hw(key) = &key else {
            unreachable!("AVX-512 CPUs have AES-NI");
        };
        let cell = LazyVgKey::with(token.vg_anywhere());
        let won: *const VgKey = cell.get(key);
        assert_eq!(cell.init(key) as *const VgKey, won);
        assert_eq!(cell.get(key) as *const VgKey, won);
    }

    // A clone of an empty cell is empty, and of a made one holds a copy of
    // the context in a block of its own, which each cell frees.
    #[test]
    fn clone_copies_the_context() {
        let Some(token) = HaveAvx512ForAesGcm::check() else {
            return;
        };
        let key = AesKey::new(&[7; 16]);
        let AesKey::Hw(key) = &key else {
            unreachable!("AVX-512 CPUs have AES-NI");
        };
        let cell = LazyVgKey::with(token.vg_anywhere());
        assert!(cell.clone().ctx.get().is_none());
        let made = cell.get(key);
        let clone = cell.clone();
        let copy = clone.ctx.get().unwrap();
        assert_ne!(copy as *const VgKey, made as *const VgKey);
        assert_eq!(copy.ctx, made.ctx);
        assert_eq!(clone.get(key).rounds, made.rounds);
    }

    // Wiping frees the context and leaves the cell empty, as a whole-value
    // wipe would.
    #[test]
    fn wipe_empties_the_cell() {
        let Some(token) = HaveAvx512ForAesGcm::check() else {
            return;
        };
        let key = AesKey::new(&[7; 16]);
        let AesKey::Hw(key) = &key else {
            unreachable!("AVX-512 CPUs have AES-NI");
        };
        let mut cell = LazyVgKey::with(token.vg_anywhere());
        let _ = cell.get(key);
        cell.wipe();
        assert!(cell.ctx.get().is_none());
    }

    // Valgrind and BINSEC cannot run VG's routines. Their leakage is VG's
    // proven contracts, which `Rind.X86_64.VgAesGcmCt` imports; this checks
    // the Rust around them, which `admin/ct-binsec` stubs by those contracts
    // (`CONTRACTS`), for each key size, under a secret key, nonce, AAD,
    // message, and tag: making the context, sealing, and opening, with a
    // clone's copy of the context too, and wiping both. The AES-NI
    // instructions of the key's setup are stubbed by fresh secrets.
    #[test]
    #[ignore = "admin/ct-binsec runs it under BINSEC"]
    fn ct_binsec_aes_gcm_prepared() {
        use crate::low::ct::into_secret;
        use crate::low::ct_binsec::{checked, length};
        use crate::low::x86_64::aes::{AesKey128, AesKey192, AesKey256};

        let t = low::force_vg_contracts();
        checked(|| {
            // One for every key, since the paths of each would multiply.
            let len = length(75);
            for key in [
                HwKey::Aes128(AesKey128::new(&into_secret([1; 16]), t.aes)),
                HwKey::Aes192(AesKey192::new(&into_secret([1; 24]), t.aes)),
                HwKey::Aes256(AesKey256::new(&into_secret([1; 32]), t.aes)),
            ] {
                let cell = LazyVgKey::with(t.aes_gcm);
                let _ = cell.get(&key);
                let (nonce, aad) = (into_secret([2; 12]), into_secret([4; 21]));
                let mut msg = into_secret([3; 75]);
                let msg = &mut msg[..len];
                for cell in [cell.clone(), cell] {
                    let vg = cell.get(&key);
                    let tag = vg.seal(&nonce, &aad, msg);
                    core::hint::black_box(vg.open(&nonce, &aad, msg, &tag));
                }
            }
        });
    }
}
