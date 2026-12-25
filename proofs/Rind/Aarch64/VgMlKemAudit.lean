module
public import Rind.HypothesisWitness
public import Rind.Aarch64.VgMlKem
import Rind.Aarch64.VgCallSail
import all Rind.VgAudit.Artifacts.MlKem.AArch64
public section

/-! VG's proofs of its ML-KEM-768 programs, as `Rind.Aarch64.VgMlKem` takes them. -/

open VG.Spec.MlKem ArmPilot.Routine rind.vg.aarch64
namespace rind.aarch64

theorem runsMlKemVg : RunsMlKemVg where
  check_ek := by
    have contract : vg_mlkem768_check_ek.contract = checkEkContract VG.AArch64.abi := by
      change vg_mlkem768_check_ek.artifact.contract = _
      rw [vg_mlkem768_check_ek.artifact.ofApi]
      rfl
    rw [← contract]
    exact vgRuns _ (Linked.artifactInputs vg_mlkem768_check_ek.artifact rfl) rfl (by decide) mlkem768_check_ek_ready
  encaps := by
    have contract : vg_mlkem768_encaps_x2_sha3_keccak_sha3.contract = encapsContract
        (mlkem768Abi.withFns ("vg_keccak_f1600_sha3" :: VG.Impl.MlKem.AArch64.Fn.perms true)) 192 := by
      change vg_mlkem768_encaps_x2_sha3_keccak_sha3.artifact.contract = _
      rw [vg_mlkem768_encaps_x2_sha3_keccak_sha3.artifact.ofApi]
      rfl
    have run := vgRuns vg_mlkem768_encaps_x2_sha3_keccak_sha3 (Linked.artifactInputs vg_mlkem768_encaps_x2_sha3_keccak_sha3.artifact rfl)
      rfl (by decide) (mlkem768_encaps_ready false)
    rw [contract] at run
    exact run
  encaps_h := by
    have contract : vg_mlkem768_encaps_h_x2_sha3_keccak_sha3.contract = encapsHContract
        (mlkem768Abi.withFns ("vg_keccak_f1600_sha3" :: VG.Impl.MlKem.AArch64.Fn.perms true)) 192 := by
      change vg_mlkem768_encaps_h_x2_sha3_keccak_sha3.artifact.contract = _
      rw [vg_mlkem768_encaps_h_x2_sha3_keccak_sha3.artifact.ofApi]
      rfl
    have run := vgRuns vg_mlkem768_encaps_h_x2_sha3_keccak_sha3 (Linked.artifactInputs vg_mlkem768_encaps_h_x2_sha3_keccak_sha3.artifact rfl)
      rfl (by decide) (mlkem768_encaps_ready true)
    rw [contract] at run
    exact run

end rind.aarch64
