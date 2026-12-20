module
public import Rind.HypothesisWitness
public import Cosim.ProgsAArch64
public import Rind.VgPublicInputs
public import VerifiedGarbage.Spec.Rsa.Contract
public import VerifiedGarbage.TCB.AArch64.Target
import all Rind.VgAudit.Artifacts.Rsa.AArch64
import all VerifiedGarbage.Artifacts.Rsa.AArch64
public section

/-!
VG's checked assembly leakage contracts. `Rind.VgAudit` binds each program
to vg-print and supplies the constant-time proof from its registration.
The modulus is public.
These results cover the assembly alone.
-/

namespace rind.aarch64

open VG rind.leakage

theorem vg_rsa_public_precompute_ct :
    ConstantTime AArch64.isa (rsaPublicPrecomputeInputs AArch64.abi).pre
      (rsaPublicPrecomputeInputs AArch64.abi).pub
      Impl.Rsa.AArch64.Fn.publicPrecompute :=
  rind.vg.aarch64.vg_rsa_public_precompute.ct

theorem vg_rsa_public_precompute_ct.witness : hypotheses_of% vg_rsa_public_precompute_ct :=
  rind.vg.paired rind.vg.aarch64.vg_rsa_public_precompute.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

end rind.aarch64
