module
public import Rind.X86_64.VgCurve25519

-- quote: rind/src/low/x86_64/curve25519_avx_ifma.rs|    pub(crate) fn x25519(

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
  apply WP.spec_mono (avx_ifma_x25519_ffi avx_ifma_x25519_runs self res scalar point
    (sysv_x86_64_call.vgcurve25519 (.avx_ifma_x25519 self res scalar point)))
  rintro r ⟨o, s, p, tmp, m, m', v, hs, hp, ho, post⟩
  unfold avx_ifma_x25519_post at post
  rw [hs, hp, ho] at post
  simp only [bytes_limbs] at post
  exact post.1

end rind.x86_64
