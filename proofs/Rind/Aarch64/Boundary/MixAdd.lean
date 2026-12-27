module
import Rind.Aarch64.Aapcs64Possible
import all Rind.Aarch64.Abi.MixAdd
import Rind.Aarch64.Boundary
import all Rind.Aarch64.MixSail
import Rind.Aarch64.MixAddBridge

theorem rind.aarch64.mixadd_possible {α} {c : rind.aarch64.aapcs64.Call α} (h : rind.aarch64.MixAddLinked c) :
    rind.abi.Possible c := by cases h <;> exact rind.aarch64.aapcs64.CallDesc.possible _

namespace rind.aarch64
open VG aapcs64
theorem mix.timing {code : Code} {p Pre} (h : ArmPilot.Routine.SailBlockCT p Pre Pub)
    (words : object code.body = ArmPilot.Routine.inlineObject p) (block : code.inline = true) :
    code.ConstantTime (Described Pre) (Public [0, 1, 2]) :=
  block_constant_time h words (fun rel rel' _ same =>
    ⟨same.gpr rel rel', same.gpr rel rel', same.gpr rel rel', same.sp rel rel'⟩) block
theorem mix.p256_constant_time : release.p256_montjmixadd.p256_montjmixadd.ConstantTime (Described (Pre .p256))
    (Public [0, 1, 2]) := mix.timing p256_sail.2.1 mix.p256_released rfl
theorem mix.p384_constant_time : release.p384_montjmixadd.p384_montjmixadd.ConstantTime (Described (Pre .p384))
    (Public [0, 1, 2]) := mix.timing p384_sail.2.1 mix.p384_released rfl
end rind.aarch64

#check_spec_boundary rind.aarch64.aapcs64_call.mixadd using rind.aarch64.mixadd_possible
  timed [rind.aarch64.mix.p256_constant_time, rind.aarch64.mix.p384_constant_time]
#check_spec_boundary rind.aarch64.mix.p256_sail
#check_spec_boundary rind.aarch64.mix.p384_sail
