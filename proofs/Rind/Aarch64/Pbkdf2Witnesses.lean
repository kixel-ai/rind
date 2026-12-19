module
public import Rind.Aarch64.HashWitnesses
public import Rind.Aarch64.Pbkdf2Vg
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec
namespace rind.aarch64.witness

private theorem inputBound : 132 ≤ maxInput := by unfold maxInput; scalar_tac

theorem pbkdf2SecretNew (h : RunsSha512) (sha512_hw : RunsSha512Hw) (hc : ∃ o, low.aarch64.cpu.HaveCryptoExt.check = ok o) :
    hypotheses_of% kdf.secret_new_spec :=
  ⟨⟨.HMAC_SHA512, .Sha512⟩, .HMAC_SHA512, rfl, rfl, ⟨h.1, h⟩, hc, emptyBytes,
    Nat.le_trans (by decide : 0 ≤ 132) inputBound, trivial⟩

theorem pbkdf2SecretDerive (h : RunsSha512) (sha512_hw : RunsSha512Hw) : hypotheses_of% kdf.secret_derive_spec := by
  obtain ⟨k, hk⟩ := key h sha512_hw
  exact ⟨.HMAC_SHA512, ⟨h.1, h⟩, sha512_hw, [], .Rind k, hk, ⟨1#u32⟩, by decide,
    emptyBytes, (Array.repeat 64#usize 0#u8).to_slice, inputBound, trivial⟩

theorem pbkdf2SecretVerify (h : RunsSha512) (sha512_hw : RunsSha512Hw) : hypotheses_of% kdf.secret_verify_spec := by
  obtain ⟨k, hk⟩ := key h sha512_hw
  exact ⟨.HMAC_SHA512, ⟨h.1, h⟩, sha512_hw, [], .Rind k, hk, ⟨1#u32⟩, by decide,
    emptyBytes, (Array.repeat 64#usize 0#u8).to_slice, inputBound, trivial⟩

end rind.aarch64.witness
