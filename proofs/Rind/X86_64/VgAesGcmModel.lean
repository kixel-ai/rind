module
public import Rind.X86_64.AesGcmModel
public import VerifiedGarbage.TCB.Mem
@[expose] public section

open Aeneas Aeneas.Std Result rind.vale

/-!
# Rust's verified-garbage context on x86_64

A cell is used for a single AES key, so the model recomputes the context on
each lookup. The cached and racing results have the same representation for
that key. The assembly call that prepares the hash powers is opaque here.

```rust
pub(crate) struct LazyVgKey {
    ctx: AtomicPtr<VgKey>,
    token: HaveAvx512ForVgAesGcm,
}

    pub(crate) fn get(&self, key: &HwKey) -> &VgKey {
        let ctx = self.ctx.load(Ordering::Acquire);
        if !ctx.is_null() {
            // SAFETY: a non-null pointer is a leaked `Box` this cell owns,
            // freed only by `wipe`, which takes `&mut self`.
            return unsafe { &*ctx };
        }
        self.init(key)
    }

    fn init(&self, key: &HwKey) -> &VgKey {
        let new = Box::into_raw(Box::new(VgKey::new(key, self.token)));
        // Two threads may race to make it: the first one stored wins, and
        // the other wipes and frees its own.
        match self
            .ctx
            .compare_exchange(ptr::null_mut(), new, Ordering::AcqRel, Ordering::Acquire)
        {
            // SAFETY: `new` is now this cell's, as above.
            Ok(_) => unsafe { &*new },
            Err(won) => {
                // SAFETY: `new` came from `Box::into_raw` and was never
                // shared; `won` is this cell's, as above.
                unsafe {
                    free(new);
                    &*won
                }
            }
        }
    }

pub(crate) struct VgKey {
    ctx: [u64; 129],
    rounds: usize,
    _token: HaveAvx512ForVgAesGcm,
}

    fn new(key: &HwKey, token: HaveAvx512ForVgAesGcm) -> Self {
        // VG's key context of `vg_aes_gcm_init` (`VG.Spec.Gcm.KeyRepr`): the
        // FIPS 197 key schedule, which rind's AES-NI round keys are, from
        // byte 0, and the hash subkey H, the zero block's encryption, at
        // bytes 240 to 255.
        let mut ctx = [0u64; 129];
        let (first, middle, last) = key.round_keys();
        #[expect(
            clippy::arithmetic_side_effects,
            reason = "an AES key has at most 13 middle round keys"
        )]
        let rounds = middle.len() + 1;
        // At most 15 round keys, in the first 30 of the context's words.
        let round_keys = core::iter::once(&first).chain(middle).chain([&last]);
        for (words, rk) in ctx.as_chunks_mut::<2>().0.iter_mut().zip(round_keys) {
            // SAFETY: every bit pattern of an `__m128i` is two valid words,
            // in the order x86_64 stores them.
            let rk: [u64; 2] = unsafe { core::mem::transmute(*rk) };
            *words = rk;
        }
        let h = u128::from_le_bytes(key.encrypt_block(&[0; 16]));
        ctx[30] = h as u64;
        ctx[31] = (h >> 64) as u64;
        // SAFETY: `ctx` is 1032 readable and writable bytes, a key context
        // of `vg_aes_gcm_init` in its first 256, and overlaps nothing on the
        // stack; the token proves the CPU has SSSE3, PCLMULQDQ, AVX, AVX2,
        // VPCLMULQDQ, and AVX-512 F.
        unsafe { asm_call!(unsafe extern "sysv64" vg_aes_gcm_prepare_vpclmul_avx512(&mut ctx)) };
        Self {
            ctx,
            rounds,
            _token: token,
        }
    }

    pub(crate) fn seal(&self, nonce: &[u8; 12], aad: &[u8], inout: &mut [u8]) -> [u8; 16] {
        let mut tag = [0u8; 16];
        let (data, len) = (inout.as_mut_ptr(), inout.len());
        // SAFETY: `self.ctx` is a prepared key context for `self.rounds`
        // rounds, 10, 12, or 14 (`new`). Each pointer is to a distinct Rust
        // object of the length the routine reads or writes, none of which
        // overlaps the stack below the return address or wraps the address
        // space, as no object does. The token proves the CPU has SSSE3,
        // PCLMULQDQ, AVX, AVX2, AVX-512 F and BW, VAES, VPCLMULQDQ, and
        // AES-NI.
        unsafe {
            asm_call!(unsafe extern "sysv64" vg_aes_gcm_seal_prepared_vaes_vpclmul_avx512(
                &self.ctx,
                self.rounds,
                nonce.as_ptr(),
                nonce.len(),
                aad.as_ptr(),
                aad.len(),
                data,
                len,
                &mut tag,
            ))
        };
        tag
    }

    pub(crate) fn open(
        &self,
        nonce: &[u8; 12],
        aad: &[u8],
        inout: &mut [u8],
        tag: &[u8; 16],
    ) -> bool {
        let (data, len) = (inout.as_mut_ptr(), inout.len());
        // SAFETY: as in `seal`, with `tag` 16 readable bytes.
        let valid = unsafe {
            asm_call!(unsafe extern "sysv64" vg_aes_gcm_open_prepared_vaes_vpclmul_avx512(
                &self.ctx,
                self.rounds,
                nonce.as_ptr(),
                nonce.len(),
                aad.as_ptr(),
                aad.len(),
                data,
                len,
                tag.as_ptr(),
                tag.len(),
            ))
        };
        valid == 1
    }

```
-/

namespace rind.x86_64

/-- The context bytes before VG computes the powers. x86 stores each round
key and the hash subkey least significant byte first. -/
def vgInitialContext (roundKeys : List Quad32) (hashKey : Quad32) : VG.Mem :=
  fun a =>
    if 240 ≤ a.toNat ∧ a.toNat < 256 then byte hashKey (a.toNat - 240)
    else (leSeqQuad32ToBytes roundKeys)[a.toNat]!

/-- The one assembly call in `VgKey::new`. -/
opaque vgPrepareContext : VG.Mem → Result VG.Mem

/-- `LazyVgKey::get`, on the one key the cell was made for. -/
def low.x86_64.aes_gcm_vg.LazyVgKey.get (_ : low.x86_64.aes_gcm_vg.LazyVgKey)
    (key : low.x86_64.aes.HwKey) : Result low.x86_64.aes_gcm_vg.VgKey := do
  let first := key.round_keys.1
  let middle := key.round_keys.2.1
  let last := key.round_keys.2.2
  let h ← low.x86_64.aes_gcm.encrypt 0 first middle last
  let ctx ← vgPrepareContext (vgInitialContext (first :: middle ++ [last]) h)
  ok { ctx, rounds := middle.length + 1 }

end rind.x86_64
