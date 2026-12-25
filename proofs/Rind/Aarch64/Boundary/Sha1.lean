module
import all ArmPilot.Bignum
import all ArmPilot.Carry
import all ArmPilot.Copy
import all ArmPilot.CopyWords
import all ArmPilot.Data
import all ArmPilot.DataWords
import all ArmPilot.Encode
import all ArmPilot.Frame
import all ArmPilot.ImmediateWords
import all ArmPilot.Lanes
import all ArmPilot.Link
import all ArmPilot.Mix
import all ArmPilot.PairWords
import all ArmPilot.Permute
import all ArmPilot.Sha
import all ArmPilot.Shift
import all ArmPilot.Simd
import all ArmPilot.Tables
import all ArmPilot.TransferWords
import all ArmPilot.Vector
import all ArmPilot.VectorWords
import Rind.Aarch64.Aapcs64Proof
import all Rind.Aarch64.Abi
import Rind.Aarch64.Boundary
import all Rind.Aarch64.Sha1HwRoutine
import all Rind.Aarch64.Sha1NohwRoutine
import all Rind.Aarch64.Sha1Sail

theorem rind.aarch64.sha1_possible {α} {c : ArmPilot.Routine.MachineCall α} :
    rind.aarch64.Sha1Linked c → rind.abi.Possible c := by
  rintro ⟨⟩ <;> exact (rind.aarch64.aapcs64.words_possible _).imp_right fun h s u _ _ => h s u

#check_spec_boundary rind.aarch64.aapcs64_call.sha1 using rind.aarch64.sha1_possible
  timed [rind.aarch64.sha1.nohw_constant_time, rind.aarch64.sha1.hw_constant_time]
#check_spec_boundary rind.aarch64.sha1Nohw.contract
#check_spec_boundary rind.aarch64.sha1Hw.contract
#check_spec_boundary rind.aarch64.sha1.nohw_constant_time
#check_spec_boundary rind.aarch64.sha1.hw_constant_time

-- A claim about other words does not time a call on the words it names.
/-- error: rind.aarch64.sha1HwCall has no constant-time theorem -/
#guard_msgs in
#check_spec_boundary rind.aarch64.aapcs64_call.sha1 using rind.aarch64.sha1_possible
  timed [rind.aarch64.sha1.nohw_constant_time]

/-- error: rind.aarch64.sha1_possible times no call of rind.aarch64.Sha1Linked -/
#guard_msgs in
#check_spec_boundary rind.aarch64.aapcs64_call.sha1 using rind.aarch64.sha1_possible
  timed [rind.aarch64.sha1.nohw_constant_time, rind.aarch64.sha1.hw_constant_time, rind.aarch64.sha1_possible]
