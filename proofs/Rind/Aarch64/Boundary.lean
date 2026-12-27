module
public import Rind.Aarch64.Aapcs64Proof
public import Rind.Aarch64.Aapcs64Result
public import Rind.Aarch64.CallBoundary
public import Rind.Aarch64.Taint
@[expose] public section

/-! What the boundary checks in `Rind.Aarch64.Boundary.*` share. Each calling
rule there names the theorem that its calls are possible, or has a line in
`Rind.CallBoundary`'s `exemptions`. -/

open VG
namespace rind.aarch64

instance : abi.CallModel @aapcs64.CallDesc.call @Code.ConstantTime 0 := ⟨⟩
instance : abi.CallModel @aapcs64.CallDesc.callUsize @Code.ConstantTime 0 := ⟨⟩

instance : abi.CallModel @aapcs64.CallDesc.callWith @Code.ConstantTime 0 := ⟨⟩

open aapcs64

/-- As `constant_time`, for a proof that names its public registers in a mask and its statics by symbol. -/
theorem masked_constant_time {code : Code} {c : Prog asm.I} {β : Type} {m} {names : List String} {Pre : β → asm.S → Prop} {Post}
    (rs : List (Fin 31)) (h : ArmPilot.Routine.SailContract c (taint.Agree names ⟨m, false⟩) Pre Post)
    (words : object code.body = ⟨Rind.AArch64.function c⟩ := by release_words)
    (pub : ((List.range 31).map taint.regOf).all (fun r =>
      (⟨m, false⟩ : taint.Taint).pub r → rs.any (·.val == r.index)) = true := by decide)
    (fn : code.inline = false := by rfl) :
    code.ConstantTime (Described fun s => ∃ x, Pre x s) (Public rs) :=
  constant_time h.constant_time words (fun rel rel' syms same => ⟨fun r hr => same.gpr rel rel' (of_decide_eq_true
    (List.all_eq_true.mp pub r (by cases r <;> decide)) hr), nofun, same.sp rel rel', by simp [syms]⟩) fn

end rind.aarch64
