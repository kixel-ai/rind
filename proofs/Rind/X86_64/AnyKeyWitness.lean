module
public import Rind.X86_64.AnyKey
public import Rind.X86_64.MlDsaApiWitnesses
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec
namespace rind.x86_64.witness

/-- `POST_QUANTUM`'s entries: one for each parameter set. -/
theorem anyKeyLoad (h : Runs) (h256 : RunsP256) (h384 : RunsP384)
    (hi : NoCurveIfma) (hr : IfmaCheckReturns) (hl : LinuxBuild)
    (h3 : RunsSha3) (hm : dsa.Mcdt) (h5 : RunsSha512) :
    hypotheses_of% anyKey.from_pkcs8_panic_free :=
  ⟨h, h256, h384, h5.held, ⟨none, hi⟩, hr, fun _ _ _ => hl,
    h3, hm, h5,
    [.s44, .s65, .s87],
    (Array.repeat 0#usize 0#u8).to_slice, trivial⟩

end rind.x86_64.witness
