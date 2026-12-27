module
import Rind.Aarch64.Aapcs64Possible
import all Rind.Aarch64.Abi.Sha1
import Rind.Aarch64.Boundary
import all Rind.Aarch64.Sha1HwRoutine
import all Rind.Aarch64.Sha1NohwRoutine
import all Rind.Aarch64.Sha1Sail

theorem rind.aarch64.sha1_possible {α} {c : rind.aarch64.aapcs64.Call α} (h : rind.aarch64.Sha1Linked c) :
    rind.abi.Possible c := by cases h <;> exact rind.aarch64.aapcs64.CallDesc.possible _

namespace rind.aarch64
open VG aapcs64
theorem sha1.nohw_timing : release.sha1.sha1_block_data_order_nohw.ConstantTime (fun s => sha1Nohw.Pre s.cpu)
    sha1.Public := words_constant_time (Pre := fun s => sha1Nohw.Pre s.cpu) nohw_constant_time nohw_released
theorem sha1.hw_timing : release.sha1.sha1_block_data_order_hw.ConstantTime
    (fun s => sha1Hw.Pre s.cpu (s.image.symbols tableName)) sha1.Public :=
  words_constant_time (Pre := fun s => sha1Hw.Pre s.cpu (s.image.symbols tableName)) hw_constant_time hw_released
end rind.aarch64

#check_spec_boundary rind.aarch64.aapcs64_call.sha1 using rind.aarch64.sha1_possible
  timed [rind.aarch64.sha1.nohw_timing, rind.aarch64.sha1.hw_timing]
#check_spec_boundary rind.aarch64.sha1Nohw.contract
#check_spec_boundary rind.aarch64.sha1Hw.contract
#check_spec_boundary rind.aarch64.sha1.nohw_constant_time
#check_spec_boundary rind.aarch64.sha1.hw_constant_time

-- A claim about other words does not time a call on the words it names.
/-- error: rind.aarch64.sha1HwCall has no constant-time theorem -/
#guard_msgs in
#check_spec_boundary rind.aarch64.aapcs64_call.sha1 using rind.aarch64.sha1_possible
  timed [rind.aarch64.sha1.nohw_timing]

/-- error: rind.aarch64.sha1_possible times no call of rind.aarch64.Sha1Linked -/
#guard_msgs in
#check_spec_boundary rind.aarch64.aapcs64_call.sha1 using rind.aarch64.sha1_possible
  timed [rind.aarch64.sha1.nohw_timing, rind.aarch64.sha1.hw_timing, rind.aarch64.sha1_possible]
