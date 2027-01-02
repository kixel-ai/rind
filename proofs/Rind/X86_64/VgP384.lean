module
public import Rind.X86_64.Generated.VgP384
public import Rind.X86_64.VgP384Audit
public import Rind.X86_64.Abi.VgP384
public import Rind.VgP384

-- quote: rind/src/low/x86_64/p384_vg.rs|    pub(crate) fn public_key(
-- quote: rind/src/low/x86_64/p384_vg.rs|    pub(crate) fn ecdsa_verify(

@[expose] public section
open Aeneas Aeneas.Std Result VG.Spec.Weierstrass

/- The Rust dispatch, argument layout and return conversion at the FFI boundary.

```rust
    pub(crate) fn public_key(self, d: &[u8; 48]) -> Option<[u8; 97]> {
        use vg::{vg_ec_p384_public_key::*, vg_ec_p384_public_key_avx2::*};
        let mut out = [0u8; 97];
        let mut scratch = Scratch::<1024>::new();
        let (o, s) = (&mut out, scratch.as_mut_ptr());
        // SAFETY: every pointer is to a distinct Rust object valid for its
        // size, so none overlaps another, the stack, or the end of the
        // address space. `self.0` proves the CPU has the AVX2 variant's
        // features.
        let ok = unsafe {
            match self.0 {
                Some(_) => {
                    let _mcdt = crate::low::Mcdt::enter();
                    asm_call!(unsafe extern "sysv64" vg_ec_p384_public_key_avx2(o, d, s))
                }
                None => asm_call!(unsafe extern "sysv64" vg_ec_p384_public_key(o, d, s)),
            }
        };
        // Whether `d` is in range is public: rind's keys and nonces always
        // are.
        (crate::low::ct::into_public(ok) == 1).then_some(out)
    }

    pub(crate) fn ecdsa_verify(self, public: &[u8; 97], e: &[u8; 48], sig: &[u8; 96]) -> bool {
        let mut scratch = Scratch::<1024>::new();
        let (e, len, s) = (e.as_ptr(), e.len(), scratch.as_mut_ptr());
        let _mcdt = crate::low::Mcdt::enter();
        // SAFETY: every pointer is to a distinct Rust object valid for its
        // size, `e` for `len` bytes, so none overlaps another, the stack, or
        // the end of the address space. `self` proves the CPU has AVX2,
        // BMI2 and ADX.
        let ok = unsafe {
            asm_call!(unsafe extern "sysv64" (vg::vg_ecdsa_p384_verify_avx2::vg_ecdsa_p384_verify_avx2)(public, e, len, sig, s))
        };
        ok == 1
    }

```
-/

namespace rind.x86_64

open rind.spec.vgP384

@[step]
theorem vg_p384_public_key_spec (self : low.x86_64.p384_vg.MulBase) (d : Std.Array U8 48#usize) :
    low.x86_64.p384_vg.MulBase.public_key self d ⦃ r =>
      match VG.Spec.EcKey.publicKey C (ofBytes (vgBytes d)) with
      | some (.affine x y) => ∃ out, r = some out ∧ vgBytes out = VG.Spec.EcKey.encodePoint (.affine x y)
      | _ => r = none ⦄ := by
  by_cases h : ∃ t, low.x86_64.cpu.HaveAdxForVg.check = ok (some t)
  · obtain ⟨t, ht⟩ := h
    apply WP.spec_mono (vg_p384_public_key_avx2_ffi vg_p384_public_key_avx2_runs self d
      (sysv_x86_64_call.vgp384 (VgP384Linked.vg_p384_public_key_avx2 t self d)))
    rintro r ⟨out, o, k, tmp, m, m', v, hd, ho, hr, post⟩
    unfold vg_p384_public_key_post at post
    rw [hd, ho] at post
    cases h : VG.Spec.EcKey.publicKey C (ofBytes (vgBytes d)) with
    | none => erw [h] at post; rw [hr, post.1]; rfl
    | some q =>
      cases q with
      | infinity => erw [h] at post; rw [hr, post.1]; rfl
      | affine x y => erw [h] at post; exact ⟨out, by rw [hr, post.1]; rfl, post.2⟩
  · apply WP.spec_mono (vg_p384_public_key_ffi vg_p384_public_key_runs self d
      (sysv_x86_64_call.vgp384 (VgP384Linked.vg_p384_public_key h self d)))
    rintro r ⟨out, o, k, tmp, m, m', v, hd, ho, hr, post⟩
    unfold vg_p384_public_key_post at post
    rw [hd, ho] at post
    cases h : VG.Spec.EcKey.publicKey C (ofBytes (vgBytes d)) with
    | none => erw [h] at post; rw [hr, post.1]; rfl
    | some q =>
      cases q with
      | infinity => erw [h] at post; rw [hr, post.1]; rfl
      | affine x y => erw [h] at post; exact ⟨out, by rw [hr, post.1]; rfl, post.2⟩

@[step]
theorem vg_p384_verify_spec (self : low.x86_64.p384_vg.Verify) (pub : Std.Array U8 97#usize)
    (e : Std.Array U8 48#usize) (sig : Std.Array U8 96#usize) :
    low.x86_64.p384_vg.Verify.ecdsa_verify self pub e sig ⦃ b =>
      b = VG.Spec.Ecdsa.verify C (vgBytes pub) (VG.Spec.Ecdsa.hashToInt C (vgBytes e)) (vgBytes sig) ⦄ := by
  apply WP.spec_mono (vg_p384_verify_ffi vg_p384_verify_runs self pub e sig (sysv_x86_64_call.vgp384 (VgP384Linked.vg_p384_verify self pub e sig)))
  rintro r ⟨pk, d, s, tmp, m, m', v, hp, hd, hs, hr, post⟩
  unfold vg_p384_verify_post at post
  erw [hp, hs, hd] at post
  rw [hr, post]
  exact (show ∀ b : Bool, decide ((if b then (1 : BitVec 32) else 0) = 1) = b from
    fun b => by cases b <;> rfl) (VG.Spec.Ecdsa.verify C (vgBytes pub)
      (VG.Spec.Ecdsa.hashToInt C (vgBytes e)) (vgBytes sig))

end rind.x86_64
