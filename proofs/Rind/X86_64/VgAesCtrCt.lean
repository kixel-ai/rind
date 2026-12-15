module
public import Rind.HypothesisWitness
public import Cosim.ProgsX86_64
public import VerifiedGarbage.Spec.Ctr.Contract
import all Rind.VgAudit.Artifacts.AesCtr.X86_64
import all VerifiedGarbage.Artifacts.AesCtr.X86_64
public section

/-!
VG's checked assembly leakage contracts. `Rind.VgAudit` binds each program
to vg-print and supplies the constant-time proof from its registration.
Only the low 32 bits of the counter are public in `ctrLeak`.
These results cover the assembly alone.
-/

namespace rind.x86_64

open VG VG.Spec.Ctr

theorem vg_aes_ctr_vaes_ct :
    ConstantTime X86_64.isa (aesContract X86_64.abi 8).pre (aesContract X86_64.abi 8).pub
      Cosim.ProgsX86_64.aesCtrVaes :=
  rind.vg.x86_64.vg_aes_ctr_vaes.ct

theorem vg_aes_ctr_vaes_ct.witness : hypotheses_of% vg_aes_ctr_vaes_ct :=
  rind.vg.paired rind.vg.x86_64.vg_aes_ctr_vaes.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

end rind.x86_64
