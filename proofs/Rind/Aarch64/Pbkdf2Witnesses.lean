module
public import Rind.Aarch64.HashWitnesses
public import Rind.Aarch64.Pbkdf2Vg
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec
namespace rind.aarch64.witness

theorem pbkdf2InputBound : 132 ≤ maxInput := by unfold maxInput; scalar_tac

theorem pbkdf2SecretNew (h : RunsSha512) (hc : ∃ o, low.aarch64.cpu.HaveCryptoExt.check = ok o) :
    hypotheses_of% kdf.secret_new_spec :=
  ⟨⟨.HMAC_SHA512, .Sha512⟩, .HMAC_SHA512, rfl, rfl, ⟨h.1, h⟩, hc, emptyBytes,
    Nat.le_trans (by decide : 0 ≤ 132) pbkdf2InputBound, trivial⟩

end rind.aarch64.witness
