module
public import Rind.Aarch64.Taint
public import RindIsa.AArch64.BignumModinv
@[expose] public section

open VG Rind.AArch64 Rind.AArch64.BignumModinv rind.aarch64.taint

namespace rind.aarch64.bignumModinv

/-- The length and all input/output/temporary pointers are public. -/
def start : Taint := ⟨0x1f, false⟩

theorem constant_time : ConstantTime isa (fun _ => True) (Agree [] start) prog := by
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp
    (show (check [] prog start).isSome = true by decide +kernel)
  exact constantTime_of_check h

end rind.aarch64.bignumModinv

/-- info: 'rind.aarch64.bignumModinv.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.bignumModinv.constant_time
