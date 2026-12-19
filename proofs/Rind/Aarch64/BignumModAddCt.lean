module
public import Rind.Aarch64.Taint
public import RindIsa.AArch64.BignumModAdd
@[expose] public section

open VG Rind.AArch64 Rind.AArch64.BignumModAdd rind.aarch64.taint

/-!
# Constant time of s2n-bignum's `bignum_modadd`

The length k (x0) and the addresses of z, x, y and m (x1 to x4) are public;
every limb may differ. The check covers the whole inline block, including
k = 0. The loops' bounds and byte offsets follow k; the limbs reach only
x7 to x9, the flags from the first limb operation through
the later steps that read them, including at exit, and the stored limbs. It assumes
nothing about the flags or any other register.
-/

namespace rind.aarch64.bignumModAdd

/-- x0 to x4: the length and the four limb addresses. -/
def start : Taint := ⟨0x1f, false⟩

/-- Any two successful runs agreeing on the length, addresses and SP have the same
branch and address trace. -/
theorem constant_time : ConstantTime isa (fun _ => True) (Agree [] start) prog := by
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp
    (show (check [] prog start).isSome = true by decide +kernel)
  exact constantTime_of_check h

end rind.aarch64.bignumModAdd

/-- info: 'rind.aarch64.bignumModAdd.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.bignumModAdd.constant_time
