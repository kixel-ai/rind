module
public import Rind.Aarch64.Generated.VgP256
public import Rind.Aarch64.Abi.VgP256
public import Rind.VgP256


-- quote: rind/src/low/aarch64/p256_vg.rs|    pub(crate) fn public_key(
-- quote: rind/src/low/aarch64/p256_vg.rs|    pub(crate) fn ecdh(
-- quote: rind/src/low/aarch64/p256_vg.rs|    pub(crate) fn verify(

@[expose] public section
open Aeneas Aeneas.Std Result VG.Spec.Weierstrass

/- The Rust dispatch, argument layout and return conversion at the FFI boundary.

```rust
    pub(crate) fn public_key(self, d: &[u8; 32]) -> Option<[u8; 65]> {
        let mut out = [0u8; 65];
        let mut scratch = Scratch::new();
        // SAFETY: every pointer is to a distinct Rust object valid for its
        // size, so none overlaps another, the stack, or the end of the
        // address space.
        let ok = unsafe {
            asm_call!(unsafe extern "C" (vg::vg_ec_p256_public_key::vg_ec_p256_public_key)(&mut out, d, scratch.as_mut_ptr()))
        };
        (ct::into_public(ok) == 1).then_some(out)
    }

    pub(crate) fn ecdh(self, d: &[u8; 32], peer: &[u8; 65]) -> Option<[u8; 32]> {
        let mut out = [0u8; 32];
        let mut scratch = Scratch::new();
        // SAFETY: as for `public_key`.
        let ok = unsafe {
            asm_call!(unsafe extern "C" (vg::vg_ecdh_p256::vg_ecdh_p256)(&mut out, d, peer, scratch.as_mut_ptr()))
        };
        (ct::into_public(ok) == 1).then_some(out)
    }

    pub(crate) fn verify(self, public: &[u8; 65], e: &[u8; 32], sig: &[u8; 64]) -> bool {
        let mut scratch = Scratch::new();
        // SAFETY: as for `public_key`, and `e` is valid for reads of its 32
        // bytes.
        let ok = unsafe {
            asm_call!(unsafe extern "C" (vg::vg_ecdsa_p256_verify::vg_ecdsa_p256_verify)(
                public,
                e.as_ptr(),
                e.len(),
                sig,
                scratch.as_mut_ptr(),
            ))
        };
        ok == 1
    }

```
-/

namespace rind.aarch64

open rind.spec.vgP256

theorem vg_p256_public_key_spec (run : vg_p256_public_key_exec)
    (self : low.aarch64.p256_vg.P256) (d : Std.Array U8 32#usize) :
    low.aarch64.p256_vg.P256.public_key self d ⦃ r =>
      match VG.Spec.EcKey.publicKey C (ofBytes (vgBytes d)) with
      | some (.affine x y) => ∃ out, r = some out ∧ vgBytes out = VG.Spec.EcKey.encodePoint (.affine x y)
      | _ => r = none ⦄ := by
  apply WP.spec_mono (vg_p256_public_key_ffi run self d
    (aapcs64_call.vgp256 (.vg_p256_public_key self d)))
  rintro r ⟨out, o, k, tmp, m, m', v, hd, ho, hr, post⟩
  unfold vg_p256_public_key_post at post
  rw [hd, ho] at post
  cases h : VG.Spec.EcKey.publicKey C (ofBytes (vgBytes d)) with
  | none => erw [h] at post; rw [hr, post.1]; rfl
  | some q =>
    cases q with
    | infinity => erw [h] at post; rw [hr, post.1]; rfl
    | affine x y => erw [h] at post; exact ⟨out, by rw [hr, post.1]; rfl, post.2⟩

theorem vg_p256_ecdh_spec (run : vg_p256_ecdh_exec)
    (self : low.aarch64.p256_vg.P256) (d : Std.Array U8 32#usize)
    (peer : Std.Array U8 65#usize) :
    low.aarch64.p256_vg.P256.ecdh self d peer ⦃ r =>
      match VG.Spec.Ecdh.exchange C (ofBytes (vgBytes d)) (vgBytes peer) with
      | some z => ∃ out, r = some out ∧ vgBytes out = z
      | none => r = none ⦄ := by
  apply WP.spec_mono (vg_p256_ecdh_ffi run self d peer
    (aapcs64_call.vgp256 (.vg_p256_ecdh self d peer)))
  rintro r ⟨out, o, k, q, tmp, m, m', v, hd, hq, ho, hr, post⟩
  unfold vg_p256_ecdh_post at post
  rw [hd, hq, ho] at post
  change (match VG.Spec.Ecdh.exchange C (ofBytes (vgBytes d)) (vgBytes peer) with
    | some z => v = 1 ∧ vgBytes out = z
    | none => v = 0 ∧ vgBytes out = List.replicate C.len 0) at post
  cases h : VG.Spec.Ecdh.exchange C (ofBytes (vgBytes d)) (vgBytes peer) with
  | none => rw [h] at post; rw [hr, post.1]; rfl
  | some z => rw [h] at post; exact ⟨out, by rw [hr, post.1]; rfl, post.2⟩

theorem vg_p256_verify_spec (run : vg_p256_verify_exec)
    (self : low.aarch64.p256_vg.P256) (pub : Std.Array U8 65#usize)
    (e : Std.Array U8 32#usize) (sig : Std.Array U8 64#usize) :
    low.aarch64.p256_vg.P256.verify self pub e sig ⦃ b =>
      b = VG.Spec.Ecdsa.verify C (vgBytes pub) (VG.Spec.Ecdsa.hashToInt C (vgBytes e)) (vgBytes sig) ⦄ := by
  apply WP.spec_mono (vg_p256_verify_ffi run self pub e sig
    (aapcs64_call.vgp256 (.vg_p256_verify self pub e sig)))
  rintro r ⟨pk, d, s, tmp, m, m', v, hp, hd, hs, hr, post⟩
  unfold vg_p256_verify_post at post
  erw [hp, hs, hd] at post
  rw [hr, post]
  exact (show ∀ b : Bool, decide ((if b then (1 : BitVec 32) else 0) = 1) = b from
    fun b => by cases b <;> rfl) (VG.Spec.Ecdsa.verify C (vgBytes pub)
      (VG.Spec.Ecdsa.hashToInt C (vgBytes e)) (vgBytes sig))

end rind.aarch64
