module
public import Rind.Aarch64.Taint
public import RindIsa.AArch64.BignumDemont
@[expose] public section

open VG Rind.AArch64 Rind.AArch64.BignumDemont rind.aarch64.taint

/-! Constant-time trace equality for s2n-bignum's generic `bignum_demont`.
The length and three pointers are public. -/

namespace rind.aarch64.bignumDemont

/-- Only x0 through x3 and SP must agree. All limbs may differ. -/
def start : Taint := ⟨0xf, false⟩

/-- Equal branch and address traces for any successful runs, including k = 0 and k = 1. -/
theorem constant_time : ConstantTime isa (fun _ => True) (Agree [] start) prog := by
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp
    (show (check [] prog start).isSome = true by decide +kernel)
  exact constantTime_of_check h

end rind.aarch64.bignumDemont

/-- info: 'rind.aarch64.bignumDemont.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.bignumDemont.constant_time
