module
public import Rind.Spec.ChaCha
public import Rind.X86_64.ChaCha20
public import Rind.X86_64.Symmetric.Funs
public import Rind.GcmSlices
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# ChaCha20 header protection, proven from rind's header-protection API to RFC 8439

The `chacha20_*` theorems state what `aead::quic::HeaderProtectionKey` returns
for ChaCha20-Poly1305's header cipher, in terms of
`chacha20.headerProtectionMask`. `Rind.X86_64.ChaCha20` proves the rounds
and block function directly from Rust. `admin/prove` writes the aarch64, armv7, and portable
proofs from this file by renaming the target.
-/

namespace rind.x86_64
open rind.x86_64.symmetric rind.x86_64.chacha20

/-- `ChaCha20Poly1305`'s implementation of `aead::quic::QuicAlgorithm`. -/
abbrev ChaChaQuic := aead.ChaCha20Poly1305.Insts.RindAeadQuicQuicAlgorithmChaCha20ArrayU832ChaCha20Poly1305State

/-- A header-protection key for ChaCha20. -/
abbrev ChaChaHeaderKey := aead.quic.HeaderProtectionKey aead.ChaCha20Poly1305 mid.chacha20.ChaCha20
  (Std.Array U8 32#usize) mid.chacha20poly1305.ChaCha20Poly1305 mid.chacha20poly1305.State

/-- The key bytes a ChaCha20 header-protection key holds. -/
abbrev headerKeyBytes (k : ChaChaHeaderKey) : List U8 := (show mid.chacha20.ChaCha20 from k).key.val

/-- `HeaderProtectionKey::expand` holds the 32 bytes it is given. -/
theorem chacha20_expand (key : Slice U8) (hk : key.length = 32) :
    aead.quic.HeaderProtectionKey.expand ChaChaQuic key ⦃ k => headerKeyBytes k = key.val ⦄ := by
  unfold aead.quic.HeaderProtectionKey.expand
  simp only [mid.chacha20.ChaCha20.Insts.RindAeadQuicSealedHeaderCipher.new]
  obtain ⟨a, ha, hav⟩ := try_from_len 32#usize key hk
  rw [ha]
  simp [core.result.Result.unwrap, mid.chacha20.ChaCha20.new, low.ct.into_secret, hav]

/-- `HeaderProtectionKey::new` holds the key's bytes. -/
theorem chacha20_new (key : Std.Array U8 32#usize) :
    aead.quic.HeaderProtectionKey.new ChaChaQuic key ⦃ k => headerKeyBytes k = key.val ⦄ := by
  unfold aead.quic.HeaderProtectionKey.new
  simp only [Array.Insts.CoreConvertAsRefSlice.as_ref, bind_ok]
  apply WP.spec_mono (chacha20_expand key.to_slice (by simp [Slice.length, Std.Array.to_slice]))
  intro k hk
  rwa [Std.Array.val_to_slice] at hk

@[step]
theorem header_protection_mask_spec (h : RunsChaCha20) (k : mid.chacha20.ChaCha20)
    (sample : Std.Array U8 16#usize) :
    mid.chacha20.ChaCha20.header_protection_mask k sample ⦃ mask =>
      mask.val.map (·.bv) =
        chacha20.headerProtectionMask (k.key.val.map (·.bv)) (sample.val.map (·.bv)) ⦄ := by
  unfold mid.chacha20.ChaCha20.header_protection_mask low.ct.public_slice
  simp only [Array.to_slice_mut, lift, bind_ok]
  step*
  have hb : block.val.length = 64 := block.property
  rw [chacha20.headerProtectionMask_eq, ← block_post]
  apply List.ext_getElem (by simp [Std.Array.make, hb])
  intro j hj _
  have hj5 : j < 5 := by simpa [Std.Array.make] using hj
  obtain rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  all_goals simp [Std.Array.make, i_post, i1_post, i2_post, i3_post, i4_post]

/-- A ChaCha20 header-protection key's mask for a sample: RFC 9001's, the
first five bytes of RFC 8439's keystream block for the key, with the sample
as the block counter and nonce. -/
theorem chacha20_mask (h : RunsChaCha20) (k : ChaChaHeaderKey) (sample : Std.Array U8 16#usize) :
    aead.quic.HeaderProtectionKey.mask ChaChaQuic k sample ⦃ mask =>
      mask.val.map (·.bv) =
        chacha20.headerProtectionMask ((headerKeyBytes k).map (·.bv)) (sample.val.map (·.bv)) ⦄ :=
  header_protection_mask_spec h k sample

end rind.x86_64
