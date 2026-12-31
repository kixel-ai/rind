module
public import Rind.X86_64.Generated.VgP256
public import Rind.X86_64.VgP256Audit
public import Rind.X86_64.Abi.VgP256
public import Rind.VgP256

-- quote: rind/src/low/x86_64/p256_vg.rs|    pub(crate) fn public_key(
-- quote: rind/src/low/x86_64/p256_vg.rs|    pub(crate) fn verify(
-- quote: rind/src/low/x86_64/p256_vg.rs|    fn width(
-- quote: rind/src/low/x86_64/p256_vg.rs|fn verify(

@[expose] public section
open Aeneas Aeneas.Std Result VG.Spec.Weierstrass

/- The Rust dispatch, argument layout and return conversion at the FFI boundary.

```rust
    pub(crate) fn public_key(self, d: &[u8; 32]) -> Option<[u8; 65]> {
        let mut out = [0u8; 65];
        let mut scratch = Scratch::<1024>::new();
        // SAFETY: every pointer is to a distinct Rust object valid for its
        // size, so none overlaps another, the stack, or the end of the
        // address space; `self.adx` proves the CPU has the routine's
        // features.
        let ok = unsafe {
            asm_call!(unsafe extern "sysv64" (vg::vg_ec_p256_public_key_adx::vg_ec_p256_public_key_adx)(
                &mut out,
                d,
                scratch.as_mut_ptr(),
            ))
        };
        (ct::into_public(ok) == 1).then_some(out)
    }

    pub(crate) fn verify(self, public: &[u8; 65], e: &[u8; 32], sig: &[u8; 64]) -> bool {
        verify(self.width(), public, e, sig)
    }

    fn width(self) -> Width {
        match self.ifma {
            Some(ifma) => Width::Ifma(ifma),
            None => Width::Adx(self.adx),
        }
    }

fn verify(width: Width, public: &[u8; 65], e: &[u8; 32], sig: &[u8; 64]) -> bool {
    use vg::*;
    let mut scratch = Scratch::<1024>::new();
    let (p, s) = (e.as_ptr(), scratch.as_mut_ptr());
    // SAFETY: `width` proves the CPU features. Each input is a distinct
    // fixed-size object, disjoint from the writable scratch space.
    let ok = unsafe {
        match width {
            Width::Adx(_) => {
                asm_call!(unsafe extern "sysv64" (vg_ecdsa_p256_verify_adx::vg_ecdsa_p256_verify_adx)(public, p, e.len(), sig, s))
            }
            Width::Ifma(_) => {
                // Its inputs are public, but `admin/ct-vartime` holds every
                // `vpmadd52luq` to the mitigation, as for RSA's public IFMA.
                let _mcdt = crate::low::Mcdt::enter();
                asm_call!(unsafe extern "sysv64" (vg_ecdsa_p256_verify_ifma::vg_ecdsa_p256_verify_ifma)(public, p, e.len(), sig, s))
            }
        }
    };
    ok == 1
}

```
-/

namespace rind.x86_64

open rind.spec.vgP256

@[step]
theorem vg_p256_public_key_spec (self : low.x86_64.p256_vg.P256) (d : Std.Array U8 32#usize) :
    low.x86_64.p256_vg.P256.public_key self d ⦃ r =>
      match VG.Spec.EcKey.publicKey C (ofBytes (vgBytes d)) with
      | some (.affine x y) => ∃ out, r = some out ∧ vgBytes out = VG.Spec.EcKey.encodePoint (.affine x y)
      | _ => r = none ⦄ := by
  apply WP.spec_mono (vg_p256_public_key_ffi vg_p256_public_key_runs self d (sysv_x86_64_call.vgp256 (VgP256Linked.vg_p256_public_key self d)))
  rintro r ⟨out, o, k, tmp, m, m', v, hd, ho, hr, post⟩
  unfold vg_p256_public_key_post at post
  rw [hd, ho] at post
  cases h : VG.Spec.EcKey.publicKey C (ofBytes (vgBytes d)) with
  | none => erw [h] at post; rw [hr, post.1]; rfl
  | some q =>
    cases q with
    | infinity => erw [h] at post; rw [hr, post.1]; rfl
    | affine x y => erw [h] at post; exact ⟨out, by rw [hr, post.1]; rfl, post.2⟩

@[step]
theorem vg_p256_verify_spec (self : low.x86_64.p256_vg.P256) (pub : Std.Array U8 65#usize)
    (e : Std.Array U8 32#usize) (sig : Std.Array U8 64#usize) :
    low.x86_64.p256_vg.P256.verify self pub e sig ⦃ b =>
      b = VG.Spec.Ecdsa.verify C (vgBytes pub) (VG.Spec.Ecdsa.hashToInt C (vgBytes e)) (vgBytes sig) ⦄ := by
  by_cases h : ∃ t, low.x86_64.cpu.HaveIfmaForCurves.check = ok (some t)
  · obtain ⟨t, ht⟩ := h
    apply WP.spec_mono (vg_p256_verify_ifma_ffi vg_p256_verify_ifma_runs self pub e sig
      (sysv_x86_64_call.vgp256 (VgP256Linked.vg_p256_verify_ifma t self pub e sig)))
    rintro r ⟨pk, d, s, tmp, m, m', v, hp, hd, hs, hr, post⟩
    unfold vg_p256_verify_post at post
    erw [hp, hs, hd] at post
    rw [hr, post]
    exact (show ∀ b : Bool, decide ((if b then (1 : BitVec 32) else 0) = 1) = b from
      fun b => by cases b <;> rfl) (VG.Spec.Ecdsa.verify C (vgBytes pub)
        (VG.Spec.Ecdsa.hashToInt C (vgBytes e)) (vgBytes sig))
  · apply WP.spec_mono (vg_p256_verify_adx_ffi vg_p256_verify_adx_runs self pub e sig
      (sysv_x86_64_call.vgp256 (VgP256Linked.vg_p256_verify_adx h self pub e sig)))
    rintro r ⟨pk, d, s, tmp, m, m', v, hp, hd, hs, hr, post⟩
    unfold vg_p256_verify_post at post
    erw [hp, hs, hd] at post
    rw [hr, post]
    exact (show ∀ b : Bool, decide ((if b then (1 : BitVec 32) else 0) = 1) = b from
      fun b => by cases b <;> rfl) (VG.Spec.Ecdsa.verify C (vgBytes pub)
        (VG.Spec.Ecdsa.hashToInt C (vgBytes e)) (vgBytes sig))

end rind.x86_64
