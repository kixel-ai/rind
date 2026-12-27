module
public import Rind.Armv7.DigestWitnesses
public import Rind.Armv7.Hkdf
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec
namespace rind.armv7.witness

/-! HKDF's hypotheses hold under HMAC-SHA-512, over SHA-512's dispatch alone. -/

private abbrev noBytes : Slice U8 := (Array.repeat 0#usize 0#u8).to_slice
private abbrev emptyInfo : Slice (Slice U8) := (Array.repeat 0#usize noBytes).to_slice

private theorem inputBound : 193 ≤ maxInput := by unfold maxInput; scalar_tac

private theorem hmac512 (h : RunsHmac512) : RunsHmac .HMAC_SHA512 := ⟨h.sha512.1, h⟩

private theorem key512 (h : RunsHmac512) : ∃ k, KeyOf .HMAC_SHA512 [] k :=
  WP.spec_exists (key_new_spec .HMAC_SHA512 (hmac512 h) noBytes (by decide) (by decide))

theorem extract (h : RunsHmac512) : hypotheses_of% kdf.salt_extract_spec := by
  obtain ⟨k, hk⟩ := key512 h
  exact ⟨.HMAC_SHA512, hmac512 h, [], k, hk, noBytes,
    Nat.le_trans (by decide : 128 ≤ 193) inputBound, by decide, trivial⟩

theorem prk (h : RunsHmac512) : hypotheses_of% kdf.prk_fill_spec := by
  obtain ⟨k, hk⟩ := key512 h
  exact ⟨.HMAC_SHA512, hmac512 h, [], k, hk, emptyInfo, inputBound, by simp, noBytes, trivial⟩

theorem expandHmac (h : RunsHmac512) : hypotheses_of% kdf.expand_hmac_spec := by
  obtain ⟨k, hk⟩ := key512 h
  exact ⟨.HMAC_SHA512, hmac512 h, [], k, hk, emptyInfo, inputBound, by simp, trivial⟩

theorem expand (h : RunsHmac512) : hypotheses_of% kdf.hkdf_fill :=
  ⟨.HMAC_SHA512, hmac512 h, noBytes, noBytes, emptyInfo, noBytes, by decide, by decide,
    Nat.le_trans (by decide : 128 ≤ 193) inputBound, by decide, inputBound, by simp, by decide, trivial⟩

theorem newPrk (h : RunsHmac512) : hypotheses_of% kdf.prk_new_fill :=
  ⟨.HMAC_SHA512, hmac512 h, noBytes, emptyInfo, noBytes, by decide, by decide, inputBound, by simp,
    by decide, trivial⟩

end rind.armv7.witness
