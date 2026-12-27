module
import Rind.Aarch64.Aapcs64Possible
import all Rind.Aarch64.Abi.PointSelect
import Rind.Aarch64.Boundary
import all Rind.Aarch64.PointSelectSail

theorem rind.aarch64.pointSelect_possible {α} {c : rind.aarch64.aapcs64.Call α} (h : rind.aarch64.PointSelectLinked c) :
    rind.abi.Possible c := by cases h <;> exact rind.aarch64.aapcs64.CallDesc.possible _

namespace rind.aarch64
open VG aapcs64
theorem pointSelect.sail_constant_time : release.bignum_point_select.bignum_aff_point_select_p521_neon.ConstantTime
    (Described fun s => ∃ _ : Unit, Pre s) (Public [0, 1]) := masked_constant_time _ sail
end rind.aarch64

#check_spec_boundary rind.aarch64.aapcs64_call.pointselect using rind.aarch64.pointSelect_possible
  timed [rind.aarch64.pointSelect.sail_constant_time]
#check_spec_boundary rind.aarch64.pointSelect.sail

-- A constant-time proof over RindIsa's `Exec` does not time a call on Arm's Sail model.
/-- error: rind.aarch64.pointSelectCall has no constant-time theorem -/
#guard_msgs in
#check_spec_boundary rind.aarch64.aapcs64_call.pointselect using rind.aarch64.pointSelect_possible
  timed [rind.aarch64.pointSelect.constant_time]
