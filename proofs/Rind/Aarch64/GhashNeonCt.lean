module
public import Rind.Aarch64.Taint
public import RindIsa.AArch64.GhashNeon
@[expose] public section

open VG Rind.AArch64.GhashNeon rind.aarch64.taint

namespace rind.aarch64.ghashNeon

/-- Key setup needs only the public pointers in x0 and x1 and the stack
pointer. The key itself can differ at every byte. -/
theorem init_constant_time :
    ConstantTime Rind.AArch64.isa (fun _ => True) (Agree [] ⟨3, false⟩) init := by
  apply constantTime_of_check (a' := ⟨3, false⟩)
  decide +kernel

/-- The accumulator, table and input pointers and the byte count (x0 through
x3), the stack pointer and the address of the static masks are public. All
memory contents, vector registers and initial flags may differ. -/
def Public := Agree [masksName] ⟨0xf, false⟩

/-- Any two completed GHASH calls with public arguments take identical
branches and access identical addresses, including across loop iterations. -/
theorem constant_time : ConstantTime Rind.AArch64.isa (fun _ => True) Public prog := by
  apply constantTime_of_check (a' := ⟨0x20f, true⟩)
  decide +kernel

end rind.aarch64.ghashNeon

/-- info: 'rind.aarch64.ghashNeon.init_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.ghashNeon.init_constant_time

/-- info: 'rind.aarch64.ghashNeon.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.ghashNeon.constant_time
