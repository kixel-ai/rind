module
public import Rind.HypothesisWitness
public import Cosim.ProgsX86_64Roots
public import VerifiedGarbage.Spec.EcKey.P384
public import VerifiedGarbage.Spec.Ecdsa.P384
public import VerifiedGarbage.Spec.Ecdsa.Verify.Generic
public import VerifiedGarbage.TCB.X86_64.Target
import all Rind.VgAudit.Artifacts.EcP384.X86_64
import all Rind.VgAudit.Artifacts.EcdsaP384.X86_64
import all VerifiedGarbage.Artifacts.EcP384.X86_64
import all VerifiedGarbage.Artifacts.EcdsaP384.X86_64
public section

/-!
VG's checked assembly leakage contracts. `Rind.VgAudit` binds each program
to vg-print and supplies the constant-time proof from its registration.
Every input of ECDSA verification is public.
These results cover the assembly alone.
-/

namespace rind.x86_64

open VG

theorem vg_ec_p384_public_key_ct :
    ConstantTime X86_64.isa (Spec.EcKey.P384.inst.publicKeyContract
        (X86_64.abi.withConsts Impl.Ecdsa.X86_64.p384.combConsts) 8).pre
      (Spec.EcKey.P384.inst.publicKeyContract
        (X86_64.abi.withConsts Impl.Ecdsa.X86_64.p384.combConsts) 8).pub
      Impl.EcKey.X86_64.Fn.publicKeyP384 :=
  rind.vg.x86_64.vg_ec_p384_public_key.ct

theorem vg_ec_p384_public_key_ct.witness : hypotheses_of% vg_ec_p384_public_key_ct :=
  rind.vg.paired rind.vg.x86_64.vg_ec_p384_public_key.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_ec_p384_public_key_adx_ct :
    ConstantTime X86_64.isa (Spec.EcKey.P384.inst.publicKeyContract
        (X86_64.abi.withConsts Impl.Ecdsa.X86_64.p384.combConsts) 8).pre
      (Spec.EcKey.P384.inst.publicKeyContract
        (X86_64.abi.withConsts Impl.Ecdsa.X86_64.p384.combConsts) 8).pub
      Impl.EcKey.X86_64.Fn.publicKeyP384Adx :=
  rind.vg.x86_64.vg_ec_p384_public_key_adx.ct

theorem vg_ec_p384_public_key_adx_ct.witness : hypotheses_of% vg_ec_p384_public_key_adx_ct :=
  rind.vg.paired rind.vg.x86_64.vg_ec_p384_public_key_adx.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_ecdsa_p384_verify_adx_ct :
    ConstantTime X86_64.isa (Spec.Ecdsa.P384.inst.verifyHashContract
        (X86_64.abi.withConsts Impl.P384.X86_64.p384v.combConsts) 104).pre
      (Spec.Ecdsa.P384.inst.verifyHashContract
        (X86_64.abi.withConsts Impl.P384.X86_64.p384v.combConsts) 104).pub
      (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHash 48 false Impl.Ecdsa.Verify.X86_64.jointVerifyP384Adx 104) :=
  rind.vg.x86_64.vg_ecdsa_p384_verify_adx.ct

theorem vg_ecdsa_p384_verify_adx_ct.witness : hypotheses_of% vg_ecdsa_p384_verify_adx_ct :=
  rind.vg.paired rind.vg.x86_64.vg_ecdsa_p384_verify_adx.artifact
    (fun _ => ⟨⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

end rind.x86_64
