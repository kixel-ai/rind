module
public import Rind.X86_64.HashWitnesses
public import Rind.X86_64.Pbkdf2
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec
namespace rind.x86_64.witness

private abbrev emptyInfo : Slice (Slice U8) := (Array.repeat 0#usize emptyBytes).to_slice

private theorem inputBound : 193 ≤ maxInput := by unfold maxInput; scalar_tac

theorem prk (h : RunsHmac512) : hypotheses_of% kdf.prk_fill_spec := by
  obtain ⟨k, hk⟩ := key h
  exact ⟨.HMAC_SHA512, hmac512 h, [], k, hk, emptyInfo, inputBound, emptyBytes, trivial⟩

theorem expandHmac (h : RunsHmac512) : hypotheses_of% kdf.expand_hmac_spec := by
  obtain ⟨k, hk⟩ := key h
  exact ⟨.HMAC_SHA512, hmac512 h, [], k, hk, emptyInfo, inputBound, trivial⟩

theorem expand (h : RunsHmac512) : hypotheses_of% kdf.hkdf_fill :=
  ⟨.HMAC_SHA512, hmac512 h, emptyBytes, emptyBytes, emptyInfo, emptyBytes,
    by decide, Nat.le_trans (by decide : 128 ≤ 193) inputBound, inputBound, by decide, trivial⟩

theorem newPrk (h : RunsHmac512) : hypotheses_of% kdf.prk_new_fill :=
  ⟨.HMAC_SHA512, hmac512 h, emptyBytes, emptyInfo, emptyBytes, by decide, inputBound, by decide, trivial⟩

theorem secretNew (h : RunsHmac512) : hypotheses_of% kdf.secret_new_spec :=
  ⟨.HMAC_SHA512, hmac512 h, emptyBytes, Nat.le_trans (by decide : 0 ≤ 193) inputBound, trivial⟩

theorem derive (h : RunsHmac512) : hypotheses_of% kdf.derive_spec := by
  obtain ⟨k, hk⟩ := key h
  exact ⟨.HMAC_SHA512, hmac512 h, [], k, hk, ⟨1#u32⟩, emptyBytes, emptyBytes,
    Nat.le_trans (by decide : 132 ≤ 193) inputBound, trivial⟩

end rind.x86_64.witness
