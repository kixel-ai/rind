module
import Rind.Program
public import Rind.HypothesisWitness
public import Cosim.Progs
public import Rind.VgGcmLeakage
public import VerifiedGarbage.TCB.AArch64.Target
import all Rind.VgAudit.Artifacts.AesGcm.AArch64
import all VerifiedGarbage.Artifacts.AesGcm.AArch64
public section

/-!
VG's checked assembly leakage contracts. `Rind.VgAudit` binds each program
to vg-print and supplies the constant-time proof from its registration.
Both operations expose the fixed count of eight powers. Open includes the authentication outcome in the public data.
These results cover the assembly alone.
-/

namespace rind.aarch64
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open VG rind.leakage.gcm

@[expose] noncomputable def aesGcmSealPreparedProgram :=
  specialize_program% Cosim.Progs.aesGcmSealPrepared

theorem vg_aes_gcm_seal_contiguous_prepared_aes_ct :
    ConstantTime AArch64.isa (sealContiguousPreparedContract AArch64.abi 2672).pre
      (sealContiguousPreparedContract AArch64.abi 2672).pub aesGcmSealPreparedProgram := by
  rw [seal_eq]
  exact rind.vg.aarch64.vg_aes_gcm_seal_contiguous_prepared_aes.ct

theorem vg_aes_gcm_seal_contiguous_prepared_aes_ct.witness : hypotheses_of% vg_aes_gcm_seal_contiguous_prepared_aes_ct := by
  rw [seal_eq]
  exact rind.vg.paired rind.vg.aarch64.vg_aes_gcm_seal_contiguous_prepared_aes.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

@[expose] noncomputable def aesGcmOpenPreparedProgram :=
  specialize_program% Cosim.Progs.aesGcmOpenPrepared

theorem vg_aes_gcm_open_prepared_aes_ct :
    ConstantTime AArch64.isa (openPreparedContract AArch64.abi 832).pre
      (openPreparedContract AArch64.abi 832).pub aesGcmOpenPreparedProgram := by
  rw [open_eq]
  exact rind.vg.aarch64.vg_aes_gcm_open_prepared_aes.ct

theorem vg_aes_gcm_open_prepared_aes_ct.witness : hypotheses_of% vg_aes_gcm_open_prepared_aes_ct := by
  rw [open_eq]
  exact rind.vg.paired rind.vg.aarch64.vg_aes_gcm_open_prepared_aes.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

@[expose] noncomputable def aesGcmPrepareProgram :=
  specialize_program% Cosim.Progs.aesGcmPrepare

theorem vg_aes_gcm_prepare_aes_ct :
    ConstantTime AArch64.isa (prepareContract AArch64.abi 0).pre
      (prepareContract AArch64.abi 0).pub aesGcmPrepareProgram :=
  rind.vg.aarch64.vg_aes_gcm_prepare_aes.ct

theorem vg_aes_gcm_prepare_aes_ct.witness : hypotheses_of% vg_aes_gcm_prepare_aes_ct :=
  rind.vg.paired rind.vg.aarch64.vg_aes_gcm_prepare_aes.artifact
    (fun _ => ⟨⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

end rind.aarch64
