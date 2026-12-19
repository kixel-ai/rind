module

public import VerifiedGarbage.Proof.Framework.AArch64.Taint
public import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved

/-!
# Taint tracking for AArch64: code without its immediates

The analysis (`Taint.step`) does not read the immediates of `movz` and `movk`:
it checks code with them zeroed (`Code.eraseImm`) exactly as the code itself
(`check_eraseImm`). Code that builds constants from immediates (e.g. a
selection from tables of points) then has its analysis checked on code whose
copies differ only in those immediates, and are now equal
(`constantTime_eraseImm_of_eq`, with that equality proven once for any
immediates): the kernel builds none of the immediates, and evaluates the
analysis of equal copies from the same taint once.
-/

@[expose] public section

namespace VG.AArch64

/-- The instruction with the immediate of a `movz` or `movk` zeroed. -/
def Instr.eraseImm : Instr → Instr
  | .movz sz d _ hw => .movz sz d 0 hw
  | .movn sz d _ hw => .movn sz d 0 hw
  | .movk sz d _ hw => .movk sz d 0 hw
  | i => i

/-- The code with the immediates of its `movz` and `movk` zeroed. -/
def Code.eraseImm : Prog isa → Prog isa
  | .block is => .block (is.map Instr.eraseImm)
  | .seq a b => .seq (eraseImm a) (eraseImm b)
  | .ite c t e => .ite c (eraseImm t) (eraseImm e)
  | .loop b c => .loop (eraseImm b) c
  | .call n b => .call n (eraseImm b)
  | .frame p b q => .frame p (eraseImm b) q
  | .icall i n b nx => .icall i n b nx

namespace Taint

theorem step_eraseImm (τ : T) (i : Instr) : step τ i.eraseImm = step τ i := by
  cases i <;> rfl

theorem checkBlock_eraseImm (τ : taint.T) (is : List isa.Instr) :
    taint.checkBlock τ (is.map Instr.eraseImm) = taint.checkBlock τ is := by
  induction is generalizing τ with
  | nil => rfl
  | cons i is ih =>
    refine (VG.Taint.checkBlock_cons (A := taint) τ _ _).trans (Eq.trans ?_ (VG.Taint.checkBlock_cons (A := taint) τ i is).symm)
    exact congr (congrArg Option.bind
      ((taint_step _ _).trans ((step_eraseImm τ i).trans (taint_step _ _).symm))) (funext ih)

theorem checkChunks_eraseImm {chunkSize : Nat} (τ : taint.T) (is : List isa.Instr) (ms : List taint.T) :
    taint.checkChunks chunkSize τ (is.map Instr.eraseImm) ms = taint.checkChunks chunkSize τ is ms := by
  induction ms generalizing τ is with
  | nil => exact checkBlock_eraseImm τ is
  | cons m ms ih =>
    simp only [VG.Taint.checkChunks, KList.take_eq, KList.drop_eq, ← List.map_take, ← List.map_drop, ih]
    exact congrArg (Option.bind · _) (checkBlock_eraseImm τ _)

theorem check_eraseImm (τ : taint.T) (c : Prog isa) (h : VG.Taint.Hint taint.T) :
    taint.check τ (Code.eraseImm c) h = taint.check τ c h := by
  induction c generalizing τ h with
  | icall => cases h <;> rfl
  | block is => cases h <;> first | rfl | exact checkChunks_eraseImm τ is _
  | seq a b iha ihb =>
    cases h <;> first | rfl | simp only [Code.eraseImm, VG.Taint.check, iha, ihb]
  | ite c t e iht ihe =>
    cases h <;> first | rfl | simp only [Code.eraseImm, VG.Taint.check, iht, ihe]
  | loop b c ih => cases h <;> first | rfl | simp only [Code.eraseImm, VG.Taint.check, ih]
  | call n b ih => cases h <;> first | rfl | simp only [Code.eraseImm, VG.Taint.check, ih]
  | frame p b q ih => cases h <;> first | rfl | simp only [Code.eraseImm, VG.Taint.check, ih]

end Taint

/-- Constant time from the analysis of the code without its immediates. -/
theorem Taint.constantTime_eraseImm {Pre : State → Prop} {Pub : State → State → Prop}
    {c : Prog isa} (τ : taint.T)
    (hpub : ∀ s₁ s₂, Pre s₁ → Pre s₂ → Pub s₁ s₂ → taint.Agree τ s₁ s₂)
    {hc : VG.Taint.Hint taint.T} (h : (taint.check τ (Code.eraseImm c) hc).isSome = true) :
    ConstantTime isa Pre Pub c :=
  VG.Taint.constantTime (A := taint) τ hpub (hc := hc) (Taint.check_eraseImm τ c hc ▸ h)

/-- Constant time from the analysis of code `c'` that is `c` without its immediates
(e.g. with copies that differ only in immediates made equal). -/
theorem Taint.constantTime_eraseImm_of_eq {Pre : State → Prop} {Pub : State → State → Prop}
    {c c' : Prog isa} (τ : taint.T)
    (hpub : ∀ s₁ s₂, Pre s₁ → Pre s₂ → Pub s₁ s₂ → taint.Agree τ s₁ s₂)
    (he : Code.eraseImm c = c') {hc : VG.Taint.Hint taint.T}
    (h : (taint.check τ c' hc).isSome = true) : ConstantTime isa Pre Pub c :=
  Taint.constantTime_eraseImm τ hpub (hc := hc) (he ▸ h)

/-- The analysis of `c` from that of `c'`, which is `c` without its immediates. -/
theorem Taint.isSome_check_of_eraseImm {c c' : Prog isa} (he : Code.eraseImm c = c')
    {τ : taint.T} {hc : VG.Taint.Hint taint.T} (h : (taint.check τ c' hc).isSome = true) :
    (taint.check τ c hc).isSome = true := by
  rw [← Taint.check_eraseImm, he]; exact h

end VG.AArch64
