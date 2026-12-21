module
public import Rind.X86_64.ChaCha20
public import Rind.X86_64.QuicDispatch
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# ChaCha20 header protection, proven from rind's header-protection API to RFC 8439

The `chacha20_*` theorems state what the header-protection API returns for
ChaCha20, in terms of `chacha20.headerProtectionMask`, through the dispatch
`Rind.X86_64.QuicDispatch` models. `Rind.X86_64.ChaCha20` proves
the rounds and mask directly from Rust. `admin/prove` writes the aarch64,
armv7, and portable proofs from this file by renaming the target.
-/

namespace rind.x86_64
open rind.x86_64.symmetric rind.x86_64.chacha20

/-! ## The header-protection API, through the modelled dispatch -/

/-- A ChaCha20 header-protection key is refused unless it is 32 bytes, and
otherwise holds them. -/
theorem chacha20_new (key : Slice U8) :
    aead.quic.HeaderProtectionKey.new aead.quic.CHACHA20 key ⦃ r =>
      if key.length = 32 then ∃ k : mid.chacha20.ChaCha20, r = .Ok (.ChaCha20 k) ∧ k.key.val = key.val
      else r = .Err .WrongLength ⦄ := by
  unfold aead.quic.HeaderProtectionKey.new aead.quic.CHACHA20
  simp only
  step*
  rcases x with a | e
  · obtain ⟨ha, hl⟩ := x_post
    have hk : key.length = 32 := by rw [Slice.length, ← ha]; exact a.property
    simp [mid.chacha20.ChaCha20.new, low.ct.into_secret, aead.quic.Masker.new, hk, ha]
  · simp [x_post]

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
