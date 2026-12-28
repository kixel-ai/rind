module
public import Rind.X86_64.VgCurve25519

-- quote: rind/src/low/x86_64/curve25519_avx_ifma.rs|    pub(crate) fn x25519(
-- quote: rind/src/low/x86_64/curve25519_avx_ifma.rs|    pub(crate) fn ed25519_verify(

@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/- The Rust dispatch, argument layout and return conversion at the FFI boundary.

```rust
    pub(crate) fn x25519(self, res: &mut [u64; 4], scalar: &[u64; 4], point: &[u64; 4]) {
        let _mcdt = low::Mcdt::enter();
        let mut scratch = Scratch::<512>::new();
        // SAFETY: `res`, `scalar`, and `point` are 32 bytes and `scratch`
        // 4096, distinct objects, so none overlaps another, the return
        // address, or the stack below it, or wraps the address space. The
        // token proves the CPU features.
        unsafe {
            asm_call!(unsafe extern "sysv64" (avx_ifma::vg_x25519_exchange_ifma::vg_x25519_exchange_ifma)(
                as_bytes_mut(res),
                as_bytes(scalar),
                as_bytes(point),
                scratch.as_mut_ptr()
            ))
        };
        // Its return value says whether `res` is zero, which the caller
        // checks itself, as on every other CPU.
    }

    pub(crate) fn ed25519_verify(self, public: &[u8; 32], msg: &[u8], sig: &[u8; 64]) -> bool {
        let _mcdt = low::Mcdt::enter();
        let mut scratch = Scratch::<1024>::new();
        // SAFETY: `public` is 32 bytes, `msg` `msg.len()`, `sig` 64, and
        // `scratch` 8192, distinct objects, so none overlaps another, the
        // return address, or the stack below it, or wraps the address space.
        // The token proves the CPU features.
        let ok = unsafe {
            asm_call!(unsafe extern "sysv64" (avx_ifma::vg_ed25519_verify_avx2_ifma::vg_ed25519_verify_avx2_ifma)(
                public,
                msg.as_ptr(),
                msg.len(),
                sig,
                scratch.as_mut_ptr()
            ))
        };
        ok == 1
    }

```
-/

namespace rind.x86_64

open low.x86_64.curve25519_avx_ifma (Curve25519AvxIfma)

@[step]
theorem avx_ifma_x25519_spec (self : Curve25519AvxIfma) (res scalar point : Std.Array U64 4#usize) :
    Curve25519AvxIfma.x25519 self res scalar point ⦃ r =>
      VG.Spec.Ed25519.encodeLE 32 (wordsNat r.val) =
        VG.Spec.X25519.x25519 (VG.Spec.Ed25519.encodeLE 32 (wordsNat scalar.val))
          (VG.Spec.Ed25519.encodeLE 32 (wordsNat point.val)) ⦄ := by
  apply WP.spec_mono (avx_ifma_x25519_ffi self res scalar point)
  rintro r ⟨o, s, p, tmp, m, m', v, hs, hp, ho, post⟩
  unfold avx_ifma_x25519_post at post
  rw [hs, hp, ho] at post
  simp only [vgLimbBytes_eq] at post
  exact post.1

@[step]
theorem avx_ifma_ed25519_verify_spec (self : Curve25519AvxIfma) (pk : Std.Array U8 32#usize) (msg : Slice U8)
    (sig : Std.Array U8 64#usize) :
    Curve25519AvxIfma.ed25519_verify self pk msg sig ⦃ b =>
      b = VG.Spec.Ed25519.verify (bvs pk.val) (bvs msg.val) (bvs sig.val) ⦄ := by
  apply WP.spec_mono (avx_ifma_ed25519_verify_ffi self pk msg sig)
  rintro r ⟨p, d, s, tmp, m, m', n, v, hn, hp, hd, hs, hr, post⟩
  unfold avx_ifma_ed25519_verify_post at post
  rw [hn, hp, hd, hs] at post
  rw [hr, post]
  exact (show ∀ b : Bool, decide ((if b then (1 : BitVec 32) else 0) = 1) = b from
    fun b => by cases b <;> rfl) (VG.Spec.Ed25519.verify (bvs pk.val) (bvs msg.val) (bvs sig.val))

end rind.x86_64
