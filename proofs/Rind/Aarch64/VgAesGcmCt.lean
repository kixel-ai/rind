module
public import Rind.HypothesisWitness
public import Cosim.Progs
public import VerifiedGarbage.Spec.Gcm.Powers8
public import VerifiedGarbage.TCB.AArch64.Target
import all Rind.VgAudit.Artifacts.AesGcm.AArch64
import all VerifiedGarbage.Artifacts.AesGcm.AArch64
public section

/-!
VG's checked assembly leakage contracts. `Rind.VgAudit` binds each program
to vg-print and supplies the constant-time proof from its registration.
The open contract includes the authentication outcome in the public data.
These results cover the assembly alone.
-/

namespace rind.aarch64

open VG VG.Spec.Gcm

theorem vg_aes_gcm_seal_with_powers_aes_ct :
    ConstantTime AArch64.isa (sealWithPowersContract AArch64.abi 800).pre
      (sealWithPowersContract AArch64.abi 800).pub Cosim.Progs.aesGcmSealWithPowers :=
  rind.vg.aarch64.vg_aes_gcm_seal_with_powers_aes.ct

theorem vg_aes_gcm_seal_with_powers_aes_ct.witness : hypotheses_of% vg_aes_gcm_seal_with_powers_aes_ct :=
  rind.vg.paired rind.vg.aarch64.vg_aes_gcm_seal_with_powers_aes.artifact
    (fun _ => ⟨⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_aes_gcm_open_with_powers_aes_ct :
    ConstantTime AArch64.isa (openWithPowersContract AArch64.abi 800).pre
      (openWithPowersContract AArch64.abi 800).pub Cosim.Progs.aesGcmOpenWithPowers :=
  rind.vg.aarch64.vg_aes_gcm_open_with_powers_aes.ct

theorem vg_aes_gcm_open_with_powers_aes_ct.witness : hypotheses_of% vg_aes_gcm_open_with_powers_aes_ct :=
  rind.vg.paired rind.vg.aarch64.vg_aes_gcm_open_with_powers_aes.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_aes_gcm_store_powers_aes_ct :
    ConstantTime AArch64.isa (storePowersContract AArch64.abi).pre
      (storePowersContract AArch64.abi).pub Cosim.Progs.aesGcmStorePowers :=
  rind.vg.aarch64.vg_aes_gcm_store_powers_aes.ct

theorem vg_aes_gcm_store_powers_aes_ct.witness : hypotheses_of% vg_aes_gcm_store_powers_aes_ct :=
  rind.vg.paired rind.vg.aarch64.vg_aes_gcm_store_powers_aes.artifact
    (fun _ => ⟨⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

end rind.aarch64
