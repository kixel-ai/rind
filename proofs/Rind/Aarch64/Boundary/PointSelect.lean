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
import all Rind.Aarch64.PointSelectSail

theorem rind.aarch64.pointSelect_possible {α} {c : ArmPilot.Routine.SailCall α} :
    rind.aarch64.PointSelectLinked c → rind.abi.Possible c := by
  rintro ⟨⟩; exact (rind.aarch64.aapcs64.sail_possible _).imp_right fun h s u _ _ => h s u

namespace rind.aarch64
open VG
theorem pointSelect.sail_constant_time : ArmPilot.Routine.SailCT (registered_sail_program%
    "rind::low::aarch64::bignum_point_select::bignum_aff_point_select_p521_neon") Pre (pointers [.x0, .x1]) :=
  fun loaded pc hs ht ⟨regs, sp⟩ => sail.constant_time loaded pc ⟨(), hs⟩ ⟨(), ht⟩
    ⟨fun r hr => regs r (by revert hr; cases r <;> decide), nofun, sp, by simp⟩
end rind.aarch64

#check_spec_boundary rind.aarch64.aapcs64_call.pointselect using rind.aarch64.pointSelect_possible
  timed [rind.aarch64.pointSelect.sail_constant_time]
#check_spec_boundary rind.aarch64.pointSelect.sail

-- A constant-time proof over RindIsa's `Exec` does not time a call on Arm's Sail model.
/-- error: rind.aarch64.pointSelectCall has no constant-time theorem -/
#guard_msgs in
#check_spec_boundary rind.aarch64.aapcs64_call.pointselect using rind.aarch64.pointSelect_possible
  timed [rind.aarch64.pointSelect.constant_time]
