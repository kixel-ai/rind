module
public import Rind.Aarch64.Aapcs64Proof
public import Rind.Aarch64.AesSail
public import Rind.Aarch64.CallBoundary
@[expose] public section

/-! What the boundary checks in `Rind.Aarch64.Boundary.*` share. Each calling
rule there names the theorem that its calls are possible, or has a line in
`Rind.CallBoundary`'s `exemptions`. -/

open VG
namespace rind.aarch64

-- What builds this target's described calls.
instance : abi.CallModel @aapcs64.CallDesc.sail @ArmPilot.Routine.SailCT 0 := ⟨⟩
instance : abi.CallModel @aapcs64.CallDesc.sailBlock @ArmPilot.Routine.SailBlockCT 0 := ⟨⟩
instance : abi.CallModel @aapcs64.CallDesc.sailBlockUsize @ArmPilot.Routine.SailBlockCT 0 := ⟨⟩
instance : abi.CallModel @aapcs64.CallDesc.words @ArmPilot.Routine.MachineCT 0 := ⟨⟩

/-- The calls' timing depends on the stack pointer, their pointers and any length alone. -/
def pointers (rs : List AArch64.Reg) (s t : asm.S) : Prop :=
  (∀ r ∈ rs, s.vg.gpr r = t.vg.gpr r) ∧ s.vg.sp = t.vg.sp

open ArmPilot.Routine in
theorem aesBlock.timing (c : Prog asm.I) {β : Type} {m} {Pre : β → asm.S → Prop} {Post} (rs : List AArch64.Reg)
    (h : SailContract c (taint.Agree [] ⟨m, false⟩) Pre Post)
    (pub : ((List.range 31).map taint.regOf).all (fun r => (⟨m, false⟩ : taint.Taint).pub r → r ∈ rs) = true := by
      decide) :
    SailCT c (fun s => ∃ x, Pre x s) (pointers rs) := fun loaded pc hs ht ⟨regs, sp⟩ =>
  h.constant_time loaded pc hs ht ⟨fun r hr => regs r (of_decide_eq_true (List.all_eq_true.mp pub r
    (by cases r <;> decide)) hr), nofun, sp, by simp⟩

end rind.aarch64
