module
public import Rind.Aarch64.Taint
public import RindIsa.AArch64.BignumMux
@[expose] public section

open VG Rind.AArch64 Rind.AArch64.BignumMux rind.aarch64.taint

/-!
# Constant time of s2n-bignum's `bignum_mux`

The length k (x1) and the addresses of z, x and y (x2, x3, x4) are public;
the selector p (x0) and every limb may differ. The check covers the whole
inline block, including k = 0. The loop's bound and addresses follow k;
p reaches only the flags, and p and the limbs only x0, x5 and the stored
limbs. It assumes nothing about the flags or any other register.
-/

namespace rind.aarch64.bignumMux

/-- x1 to x4: the length and the three limb addresses. -/
def start : Taint := ⟨0x1e, false⟩

/-- Any two successful runs agreeing on the length, addresses and SP have the same
branch and address trace, whatever the selector. -/
theorem constant_time : ConstantTime isa (fun _ => True) (Agree [] start) prog := by
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp
    (show (check [] prog start).isSome = true by decide +kernel)
  exact constantTime_of_check h

end rind.aarch64.bignumMux

/-- info: 'rind.aarch64.bignumMux.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.bignumMux.constant_time
