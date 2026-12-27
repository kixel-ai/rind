module
public import Rind.X86_64.AnyKey
public import Rind.X86_64.MlDsaApiWitnesses
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec
namespace rind.x86_64.witness

/-- Use the same parameter dictionaries as the individual loader witnesses,
with an entry for each parameter set. -/
theorem anyKeyLoad (h : Runs) (h256 : RunsP256) (h384 : RunsP384)
    (hi : NoCurveIfma) (hr : IfmaCheckReturns) (hl : LinuxBuild)
    (h3 : RunsSha3) (hm : dsa.Mcdt) (h5 : RunsSha512) :
    hypotheses_of% anyKey.from_pkcs8_panic_free := by
  obtain ⟨_, _, _, _, a, ao, ap, ab, ag, al, _, _⟩ := dsa.pkcs44 h3 hm h.1
  obtain ⟨_, _, _, _, b, bo, bp, bb, bg, bl, _, _⟩ := dsa.pkcs65 h3 hm h.1
  obtain ⟨_, _, _, _, c, co, cp, cb, cg, cl, _, _⟩ := dsa.pkcs87 h3 hm h.1
  exact ⟨h, h256, h384, h5.held, ⟨none, hi⟩, hr, fun _ _ _ => hl,
    h3, hm, h5,
    [.ml44 a ao ap ab ag al, .ml65 b bo bp bb bg bl, .ml87 c co cp cb cg cl],
    (Array.repeat 0#usize 0#u8).to_slice, trivial⟩

end rind.x86_64.witness
