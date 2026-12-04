import Rind.HypothesisWitness
import Rind.Armv7.Ed25519
import Rind.Armv7.X25519

open Aeneas Aeneas.Std Result
namespace rind.armv7.witness

theorem x25519Generate (h : Runs) (hc : ∃ o, NeonCheck o) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% x25519_generate := by
  obtain ⟨o, ho⟩ := hc
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨o, h, ho, r, out, hr, trivial⟩

theorem ed25519Generate (h : Runs) (hs : RunsSha512) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% ed25519_generate := by
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨h, hs, r, out, hr, trivial⟩

end rind.armv7.witness
