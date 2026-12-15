module
public import Rind.HypothesisWitness
public import Cosim.ProgsAArch64
public import VerifiedGarbage.Spec.EcKey.P384
public import VerifiedGarbage.Spec.Ecdsa.P384
public import VerifiedGarbage.Spec.Ecdsa.Verify.Generic
public import VerifiedGarbage.TCB.AArch64.Target
import all Rind.VgAudit.Artifacts.EcP384.AArch64
import all Rind.VgAudit.Artifacts.EcdsaP384.AArch64
import all VerifiedGarbage.Artifacts.EcP384.AArch64
import all VerifiedGarbage.Artifacts.EcdsaP384.AArch64
public section

/-!
VG's checked assembly leakage contracts. `Rind.VgAudit` binds each program
to vg-print and supplies the constant-time proof from its registration.
Every input of ECDSA verification is public.
These results cover the assembly alone.
-/

namespace rind.aarch64

open VG

theorem vg_ec_p384_public_key_ct :
    ConstantTime AArch64.isa (Spec.EcKey.P384.inst.publicKeyContract
        (AArch64.abi.withConsts Impl.Ecdsa.AArch64.p384.combConsts)).pre
      (Spec.EcKey.P384.inst.publicKeyContract
        (AArch64.abi.withConsts Impl.Ecdsa.AArch64.p384.combConsts)).pub
      Impl.EcKey.AArch64.Fn.publicKeyP384 :=
  rind.vg.aarch64.vg_ec_p384_public_key.ct

theorem vg_ec_p384_public_key_ct.witness : hypotheses_of% vg_ec_p384_public_key_ct :=
  rind.vg.paired rind.vg.aarch64.vg_ec_p384_public_key.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_ecdsa_p384_verify_ct :
    ConstantTime AArch64.isa (Spec.Ecdsa.P384.inst.verifyHashContract
        (AArch64.abi.withConsts Impl.Ecdsa.Verify.AArch64.P384Joint.p384v.combConsts) 80).pre
      (Spec.Ecdsa.P384.inst.verifyHashContract
        (AArch64.abi.withConsts Impl.Ecdsa.Verify.AArch64.P384Joint.p384v.combConsts) 80).pub
      Impl.Ecdsa.Verify.AArch64.Fn.verifyHashP384 :=
  rind.vg.aarch64.vg_ecdsa_p384_verify.ct

theorem vg_ecdsa_p384_verify_ct.witness : hypotheses_of% vg_ecdsa_p384_verify_ct :=
  rind.vg.paired rind.vg.aarch64.vg_ecdsa_p384_verify.artifact
    (fun _ => ⟨⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

end rind.aarch64
