module
public import Rind.X86_64.ClassicalKeyLoad
public import Rind.X86_64.RsaWitnesses
@[expose] public section

open Aeneas Aeneas.Std Result
noncomputable section
namespace rind.x86_64.witness

open classicalKey

theorem classicalKeyLoad (h : Runs) (h256 : RunsP256) (h384 : RunsP384) (held : Held)
    (hi : NoCurveIfma) (hr : IfmaCheckReturns) (hl : LinuxBuild) (h5 : RunsSha512) :
    hypotheses_of% classicalKey.from_pkcs8_panic_free :=
  ⟨h, h256, h384, held, ⟨none, hi⟩, hr, fun _ _ _ => hl, h5,
    (Array.repeat 0#usize 0#u8).to_slice, trivial⟩

end rind.x86_64.witness
