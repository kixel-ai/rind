module
public import Rind.Aarch64.Taint
public import RindIsa.AArch64.Argon2
@[expose] public section

open VG Rind.AArch64.Argon2 rind.aarch64.taint

namespace rind.aarch64.argon2

/-- The pointers, output mode and stack pointer are public. All block
contents and vector registers can differ between the two executions. -/
theorem constant_time (sha : Bool) :
    ConstantTime Rind.AArch64.isa (fun _ => True) (Agree [] ⟨0xf, false⟩) (prog sha) := by
  apply constantTime_of_check (a' := ⟨0xff, true⟩)
  cases sha <;> decide +kernel

end rind.aarch64.argon2

/-- info: 'rind.aarch64.argon2.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.argon2.constant_time
