module
public import Rind.X86_64.ShaBlocks
@[expose] public section

open Aeneas.Std Result
namespace rind.x86_64.witness

/-- The entry and dispatch checks required by the SHA-256 block proof. -/
def Sha256Checks : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧ low.entry.Entry.assert_held = ok () ∧
-- BEGIN x86_64
    ∃ p, low.x86_64.sha256_mux.path = ok p
-- END x86_64
/- BEGIN aarch64
    ∃ t, low.x86_64.cpu.HaveCryptoExt.check = ok (some t)
END aarch64 -/

theorem sha256Blocks (h : Sha256Checks) : Sha256Blocks := ⟨h.1, h.2.1, h.2.2⟩

end rind.x86_64.witness
