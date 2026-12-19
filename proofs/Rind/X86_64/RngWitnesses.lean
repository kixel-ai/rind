module
public import Rind.HypothesisWitness
public import Rind.X86_64.Ed25519Keys
public import Rind.X86_64.P256Agreement
public import Rind.X86_64.P384Agreement
public import Rind.X86_64.P521Agreement
public import Rind.X86_64.X25519Agreement
@[expose] public section

open Aeneas Aeneas.Std Result
namespace rind.x86_64.witness
open rind.x86_64.nist rind.x86_64.curve25519

private abbrev bytes (n : Usize) := (Array.repeat n 0#u8).to_slice

theorem x25519Generate (h : Runs) (hc : ∃ o, CurveIfma o) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% x25519_generate := by
  obtain ⟨o, ho⟩ := hc
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨o, h, ho, r, out, hr, trivial⟩

theorem ed25519Generate (h : Runs) (hs : RunsSha512) (hi : NoCurveIfma) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% ed25519_generate := by
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨h, hs, hi, r, out, hr, trivial⟩

theorem p256Generate (h : Runs) (hc : RunsP256)
    (hd : ∀ i, ∃ p, mid.p256.PrivateKey.draw i (Array.repeat 32#usize 0#u8).to_slice = ok p) :
    hypotheses_of% p256_generate :=
  ⟨h, hc, fun i => (hd i).choose, fun i => (hd i).choose_spec, trivial⟩

theorem p384Generate (h : Runs) (hc : RunsP384)
    (hd : ∀ i, ∃ p, mid.p384.PrivateKey.draw i (Array.repeat 48#usize 0#u8).to_slice = ok p) :
    hypotheses_of% p384_generate :=
  ⟨h, hc, fun i => (hd i).choose, fun i => (hd i).choose_spec, trivial⟩

theorem p521Generate (h : Runs)
    (hd : ∀ i, ∃ p, mid.p521.PrivateKey.draw i (Array.repeat 66#usize 0#u8).to_slice = ok p) :
    hypotheses_of% p521_generate :=
  ⟨h, fun i => (hd i).choose, fun i => (hd i).choose_spec, trivial⟩

theorem x25519FromScalar (h : Runs) (hc : NoCurveIfma) : hypotheses_of% x25519_from_scalar :=
  ⟨none, h, hc, bytes 32#usize, trivial⟩

theorem p256FromScalar (h : Runs) (hc : RunsP256) : hypotheses_of% p256_from_scalar :=
  ⟨h, hc, bytes 32#usize, trivial⟩

theorem p384FromScalar (h : Runs) (hc : RunsP384) : hypotheses_of% p384_from_scalar :=
  ⟨h, hc, bytes 48#usize, trivial⟩

theorem p521FromScalar (h : Runs) : hypotheses_of% p521_from_scalar :=
  ⟨h, bytes 0#usize, trivial⟩

theorem ed25519Pkcs8 (h : Runs) (hs : RunsSha512) (hi : NoCurveIfma) :
    hypotheses_of% ed25519_pkcs8_panic_free :=
  ⟨h, hs, hi, bytes 32#usize, trivial⟩

theorem ed25519Load (h : Runs) (hs : RunsSha512) (hi : NoCurveIfma) :
    hypotheses_of% ed25519_from_seed_and_public_key :=
  ⟨h, hs, hi, bytes 32#usize, bytes 32#usize, trivial⟩

end rind.x86_64.witness
