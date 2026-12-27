module
import Rind.Aarch64.Aapcs64Possible
import all Rind.Aarch64.Abi.Sha256
import Rind.Aarch64.Boundary
import all Rind.Aarch64.Sha256HwAsm
import all Rind.Aarch64.Sha256Sail
import all Rind.Aarch64.Sha256ScalarAsm
import Rind.Aarch64.Sha256Hw
import Rind.Aarch64.Sha256x4

theorem rind.aarch64.sha256_possible {α} {c : rind.aarch64.aapcs64.Call α} (h : rind.aarch64.Sha256Linked c) :
    rind.abi.Possible c := by cases h <;> exact rind.aarch64.aapcs64.CallDesc.possible _

namespace rind.aarch64
open VG aapcs64
-- SHA-256's proofs name K256's address public too, which the loaded image fixes.
theorem sha256.timing {code : Code} {p Pre} (h : ArmPilot.Routine.SailCT p Pre sha256hw.Pub)
    (words : object code.body = ⟨Rind.AArch64.function p⟩) (fn : code.inline = false) :
    code.ConstantTime (Described Pre) (Public [0, 1, 2]) :=
  constant_time h words (fun rel rel' syms same =>
    ⟨same.gpr rel rel', same.gpr rel rel', same.gpr rel rel', same.sp rel rel', by rw [syms]⟩) fn
theorem sha256hw.sail_constant_time : release.sha256.sha256_block_data_order_hw.ConstantTime (Described Pre)
    (Public [0, 1, 2]) := sha256.timing sha256_block_data_order_hw_sail.2.1 released rfl
theorem sha256Scalar.sail_constant_time : release.sha256.sha256_block_data_order_nohw.ConstantTime (Described Pre)
    (Public [0, 1, 2]) := sha256.timing sha256_block_data_order_nohw_sail.2.1 released rfl
theorem sha256x4.sail_constant_time : release.sha256x8.sha256_compress_x4.ConstantTime (Described Pre)
    (Public [0, 1, 2, 3, 4, 5]) :=
  aapcs64.constant_time sha256_compress_x4_sail.2.1 released fun rel rel' syms same =>
    ⟨same.gpr rel rel', same.gpr rel rel', same.gpr rel rel', same.gpr rel rel', same.gpr rel rel', same.gpr rel rel',
      same.sp rel rel', by rw [syms]⟩
end rind.aarch64

#check_spec_boundary rind.aarch64.aapcs64_call.sha256 using rind.aarch64.sha256_possible
  timed [rind.aarch64.sha256Scalar.sail_constant_time, rind.aarch64.sha256hw.sail_constant_time,
    rind.aarch64.sha256x4.sail_constant_time]
#check_spec_boundary rind.aarch64.sha256hw.sha256_block_data_order_hw_correct
#check_spec_boundary rind.aarch64.sha256Scalar.sha256_block_data_order_nohw_correct
#check_spec_boundary rind.aarch64.sha256hw.sha256_block_data_order_hw_sail
#check_spec_boundary rind.aarch64.sha256Scalar.sha256_block_data_order_nohw_sail
#check_spec_boundary rind.aarch64.sha256x4.sha256_compress_x4_sail
