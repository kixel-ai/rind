module
public import Rind.Aarch64.Taint
public import RindIsa.AArch64.BignumEq
@[expose] public section

open VG Rind.AArch64 Rind.AArch64.BignumEq rind.aarch64.taint

/-!
# Constant time of s2n-bignum's `bignum_eq`

The lengths m and n (x0, x2) and the limbs' addresses (x1, x3) are public;
every limb may differ. The check covers the whole inline block up to the
final RET's offset: both orders of m and n, `m = n`, and zero lengths. The
loops' bounds and addresses follow the lengths; the limbs reach only the load
register x4, the accumulator x5, the reused x2, the flags and the result. It assumes
nothing about the flags or any other register.
-/

namespace rind.aarch64.bignumEq

/-- x0 to x3: the two lengths and the two limb addresses. -/
def start : Taint := ⟨0xf, false⟩

/-- Any two successful runs agreeing on the lengths, addresses and SP have the same
branch and address trace. -/
theorem constant_time : ConstantTime isa (fun _ => True) (Agree [] start) prog := by
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp
    (show (check [] prog start).isSome = true by decide +kernel)
  exact constantTime_of_check h

end rind.aarch64.bignumEq

/-- info: 'rind.aarch64.bignumEq.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.bignumEq.constant_time
