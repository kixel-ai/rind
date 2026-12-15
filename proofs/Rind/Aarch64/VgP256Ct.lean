module
public import Rind.HypothesisWitness
public import Cosim.ProgsAArch64
public import VerifiedGarbage.Spec.Ecdh.P256
public import VerifiedGarbage.Spec.EcKey.P256
public import VerifiedGarbage.Spec.Ecdsa.P256
public import VerifiedGarbage.Spec.Ecdsa.Verify.Generic
public import VerifiedGarbage.TCB.AArch64.Target
import all Rind.VgAudit.Artifacts.EcP256.AArch64
import all Rind.VgAudit.Artifacts.EcdhP256.AArch64
import all Rind.VgAudit.Artifacts.EcdsaP256.AArch64
import all VerifiedGarbage.Artifacts.EcP256.AArch64
import all VerifiedGarbage.Artifacts.EcdhP256.AArch64
import all VerifiedGarbage.Artifacts.EcdsaP256.AArch64
public section

/-!
VG's checked assembly leakage contracts. `Rind.VgAudit` binds each program
to vg-print and supplies the constant-time proof from its registration.
The ECDH peer key and every input of ECDSA verification are public.
These results cover the assembly alone.
-/

namespace rind.aarch64

open VG

theorem vg_ec_p256_public_key_ct :
    ConstantTime AArch64.isa (Spec.EcKey.P256.inst.publicKeyContract
        (AArch64.abi.withConsts Impl.Ecdsa.AArch64.p256.combConsts)).pre
      (Spec.EcKey.P256.inst.publicKeyContract
        (AArch64.abi.withConsts Impl.Ecdsa.AArch64.p256.combConsts)).pub
      Impl.EcKey.AArch64.Fn.publicKeyP256 :=
  rind.vg.aarch64.vg_ec_p256_public_key.ct

theorem vg_ec_p256_public_key_ct.witness : hypotheses_of% vg_ec_p256_public_key_ct :=
  rind.vg.paired rind.vg.aarch64.vg_ec_p256_public_key.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_ecdh_p256_ct :
    ConstantTime AArch64.isa (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P256.inst AArch64.abi).pre
      (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P256.inst AArch64.abi).pub
      Impl.Ecdh.AArch64.Fn.exchangeP256 :=
  rind.vg.aarch64.vg_ecdh_p256.ct

theorem vg_ecdh_p256_ct.witness : hypotheses_of% vg_ecdh_p256_ct :=
  rind.vg.paired rind.vg.aarch64.vg_ecdh_p256.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_ecdsa_p256_verify_ct :
    ConstantTime AArch64.isa (Spec.Ecdsa.P256.inst.verifyHashContract
        (AArch64.abi.withConsts Impl.Ecdsa.Verify.AArch64.P256Joint.p256v.combConsts) 80).pre
      (Spec.Ecdsa.P256.inst.verifyHashContract
        (AArch64.abi.withConsts Impl.Ecdsa.Verify.AArch64.P256Joint.p256v.combConsts) 80).pub
      Impl.Ecdsa.Verify.AArch64.P256Allocated.Fn.verifyHash :=
  rind.vg.aarch64.vg_ecdsa_p256_verify.ct

theorem vg_ecdsa_p256_verify_ct.witness : hypotheses_of% vg_ecdsa_p256_verify_ct :=
  rind.vg.paired rind.vg.aarch64.vg_ecdsa_p256_verify.artifact
    (fun _ => ⟨⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

end rind.aarch64
