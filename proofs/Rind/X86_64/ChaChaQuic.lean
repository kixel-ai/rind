module
public import Rind.Spec.ChaCha
public import Rind.X86_64.ChaCha20
public import Rind.X86_64.QuicDispatch
public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# ChaCha20 header protection, proven from rind's header-protection API to RFC 8439

The `chacha20_mask` theorem states what the header-protection API returns for
ChaCha20, in terms of `chacha20.headerProtectionMask`, through the dispatch
`Rind.X86_64.QuicDispatch` models. `Rind.X86_64.ChaCha20` proves
the rounds and block function directly from Rust. `admin/prove` writes the aarch64,
armv7, and portable proofs from this file by renaming the target.
-/

namespace rind.x86_64
open rind.x86_64.symmetric rind.x86_64.chacha20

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

/-! ## The header-protection API, through the modelled dispatch -/

/-- A ChaCha20 header-protection key's mask for a sample: RFC 9001's, the
first five bytes of RFC 8439's keystream block for the key, with the sample
as the block counter and nonce. -/
theorem chacha20_mask (h : RunsChaCha20) (k : mid.chacha20.ChaCha20) (sample : Std.Array U8 16#usize) :
    aead.quic.HeaderProtectionKey.mask (.ChaCha20 k) sample ⦃ mask =>
      mask.val.map (·.bv) =
        chacha20.headerProtectionMask (k.key.val.map (·.bv)) (sample.val.map (·.bv)) ⦄ := by
  unfold aead.quic.HeaderProtectionKey.mask aead.quic.Masker.mask
  exact header_protection_mask_spec h k sample

end rind.x86_64
