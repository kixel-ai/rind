module
public import Rind.Aarch64.Taint
public import RindIsa.AArch64.BignumDemont
@[expose] public section

open VG Rind.AArch64 Rind.AArch64.BignumDemont rind.aarch64.taint

/-! Constant-time trace equality for s2n-bignum's generic `bignum_demont`.
The length and three pointers are public. -/

namespace rind.aarch64.bignumDemont

def start : Taint := ⟨0xf, false⟩

theorem constant_time : ConstantTime isa (fun _ => True) (Agree [] start) prog := by
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp
    (show (check [] prog start).isSome = true by decide +kernel)
  exact constantTime_of_check h

end rind.aarch64.bignumDemont

/-- info: 'rind.aarch64.bignumDemont.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.bignumDemont.constant_time
