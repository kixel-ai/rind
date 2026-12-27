module
import Rind.Aarch64.Aapcs64Possible
import all Rind.Aarch64.Abi.MlDsa
import Rind.Aarch64.Boundary
import all Rind.Aarch64.MlDsaAccSail

theorem rind.aarch64.mldsa_possible {α} {c : rind.aarch64.aapcs64.Call α} (h : rind.aarch64.MlDsaLinked c) :
    rind.abi.Possible c := by cases h <;> exact rind.aarch64.aapcs64.CallDesc.possible _

namespace rind.aarch64
open VG aapcs64
theorem acc.timing {n p} {code : Code} (h : ArmPilot.Routine.SailBlockCT p (Pre n) Pub)
    (words : object code.body = ArmPilot.Routine.inlineObject p) (block : code.inline = true) :
    code.ConstantTime (Described (Pre n)) (Public [0, 1, 2]) :=
  block_constant_time h words (fun rel rel' _ same =>
    ⟨same.gpr rel rel', same.gpr rel rel', same.gpr rel rel', same.sp rel rel'⟩) block
theorem acc.l4_constant_time : release.mldsa_pointwise_acc_l4.mldsa_pointwise_acc_l4.ConstantTime
    (Described (Pre 4)) (Public [0, 1, 2]) := acc.timing l4_sail.2.1 (by release_words) rfl
theorem acc.l5_constant_time : release.mldsa_pointwise_acc_l5.mldsa_pointwise_acc_l5.ConstantTime
    (Described (Pre 5)) (Public [0, 1, 2]) := acc.timing l5_sail.2.1 (by release_words) rfl
theorem acc.l7_constant_time : release.mldsa_pointwise_acc_l7.mldsa_pointwise_acc_l7.ConstantTime
    (Described (Pre 7)) (Public [0, 1, 2]) := acc.timing l7_sail.2.1 (by release_words) rfl
end rind.aarch64

#check_spec_boundary rind.aarch64.aapcs64_call.mldsa using rind.aarch64.mldsa_possible
  timed [rind.aarch64.acc.l4_constant_time, rind.aarch64.acc.l5_constant_time, rind.aarch64.acc.l7_constant_time]

-- A constant-time proof over RindIsa's `Exec` does not time a call on Arm's Sail model.
/-- error: rind.aarch64.l7Call has no constant-time theorem -/
#guard_msgs in
#check_spec_boundary rind.aarch64.aapcs64_call.mldsa using rind.aarch64.mldsa_possible
  timed [rind.aarch64.acc.l4_constant_time, rind.aarch64.acc.l5_constant_time, rind.aarch64.MlDsaCt.pointwise_acc_l7_ct]
