module

public import VerifiedGarbage.Proof.Framework.AArch64.Taint
public import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
public import VerifiedGarbage.Proof.Framework.AArch64.VectorTaint
import VerifiedGarbage.Proof.Framework.Mem

/-!
# Taint tracking for AArch64: code without its immediates and offsets

As `TaintErase.lean`, for every immediate the analysis (`Taint.step`) does not
read: those of `movz` and `movk`, the offsets of loads and stores, the
immediates of `add` and `sub`, and the amounts of shifts and rotations
(`Instr.eraseOff`). The field operations of a curve on different slots of a
working space differ only in their offsets: without them they are the same
code (proven once for any slots), and the kernel, which caches the analysis
of the same code from the same taint, analyses each once. The same holds of
the vector-aware analysis (`VectorTaint`).
-/

@[expose] public section

namespace VG.AArch64

/-- The instruction with every immediate that `Taint.step` does not read zeroed. -/
def Instr.eraseOff : Instr → Instr
  | .movz sz d _ hw => .movz sz d 0 hw
  | .movn sz d _ hw => .movn sz d 0 hw
  | .movk sz d _ hw => .movk sz d 0 hw
  | .ldr sz t n _ => .ldr sz t n 0
  | .str sz t n _ => .str sz t n 0
  | .ldrb t n _ => .ldrb t n 0
  | .strb t n _ => .strb t n 0
  | .addImm sz d n _ => .addImm sz d n 0
  | .subImm sz d n _ => .subImm sz d n 0
  | .lsl sz d n _ => .lsl sz d n 0
  | .lsr sz d n _ => .lsr sz d n 0
  | .ror sz d n _ => .ror sz d n 0
  | i => i

/-- The code with the immediates of its instructions erased (`Instr.eraseOff`). -/
def Code.eraseOff : Prog isa → Prog isa
  | .block is => .block (is.map Instr.eraseOff)
  | .seq a b => .seq (eraseOff a) (eraseOff b)
  | .ite c t e => .ite c (eraseOff t) (eraseOff e)
  | .loop b c => .loop (eraseOff b) c
  | .call n b => .call n (eraseOff b)
  | .frame p b q => .frame p (eraseOff b) q
  | .icall i n b nx => .icall i n b nx

namespace Taint

theorem step_eraseOff (τ : T) (i : Instr) : step τ i.eraseOff = step τ i := by
  cases i <;> rfl

theorem checkBlock_eraseOff (τ : taint.T) (is : List isa.Instr) :
    taint.checkBlock τ (is.map Instr.eraseOff) = taint.checkBlock τ is := by
  induction is generalizing τ with
  | nil => rfl
  | cons i is ih =>
    refine (VG.Taint.checkBlock_cons (A := taint) τ _ _).trans (Eq.trans ?_ (VG.Taint.checkBlock_cons (A := taint) τ i is).symm)
    exact congr (congrArg Option.bind
      ((taint_step _ _).trans ((step_eraseOff τ i).trans (taint_step _ _).symm))) (funext ih)

theorem checkChunks_eraseOff {chunkSize : Nat} (τ : taint.T) (is : List isa.Instr) (ms : List taint.T) :
    taint.checkChunks chunkSize τ (is.map Instr.eraseOff) ms = taint.checkChunks chunkSize τ is ms := by
  induction ms generalizing τ is with
  | nil => exact checkBlock_eraseOff τ is
  | cons m ms ih =>
    simp only [VG.Taint.checkChunks, KList.take_eq, KList.drop_eq, ← List.map_take, ← List.map_drop, ih]
    exact congrArg (Option.bind · _) (checkBlock_eraseOff τ _)

theorem check_eraseOff (τ : taint.T) (c : Prog isa) (h : VG.Taint.Hint taint.T) :
    taint.check τ (Code.eraseOff c) h = taint.check τ c h := by
  induction c generalizing τ h with
  | icall => cases h <;> rfl
  | block is => cases h <;> first | rfl | exact checkChunks_eraseOff τ is _
  | seq a b iha ihb =>
    cases h <;> first | rfl | simp only [Code.eraseOff, VG.Taint.check, iha, ihb]
  | ite c t e iht ihe =>
    cases h <;> first | rfl | simp only [Code.eraseOff, VG.Taint.check, iht, ihe]
  | loop b c ih => cases h <;> first | rfl | simp only [Code.eraseOff, VG.Taint.check, ih]
  | call n b ih => cases h <;> first | rfl | simp only [Code.eraseOff, VG.Taint.check, ih]
  | frame p b q ih => cases h <;> first | rfl | simp only [Code.eraseOff, VG.Taint.check, ih]

end Taint

namespace VectorTaint

/-- The vector-aware analysis reads no more of an instruction's immediates
than `Taint.step` does. -/
theorem step_eraseOff (τ : T) (i : Instr) : step τ i.eraseOff = step τ i := by
  cases i <;> rfl

theorem checkBlock_eraseOff (τ : taint.T) (is : List isa.Instr) :
    taint.checkBlock τ (is.map Instr.eraseOff) = taint.checkBlock τ is := by
  induction is generalizing τ with
  | nil => rfl
  | cons i is ih =>
    refine (VG.Taint.checkBlock_cons (A := taint) τ _ _).trans (Eq.trans ?_ (VG.Taint.checkBlock_cons (A := taint) τ i is).symm)
    exact congr (congrArg Option.bind
      ((taint_step _ _).trans ((step_eraseOff τ i).trans (taint_step _ _).symm))) (funext ih)

theorem checkChunks_eraseOff {chunkSize : Nat} (τ : taint.T) (is : List isa.Instr) (ms : List taint.T) :
    taint.checkChunks chunkSize τ (is.map Instr.eraseOff) ms = taint.checkChunks chunkSize τ is ms := by
  induction ms generalizing τ is with
  | nil => exact checkBlock_eraseOff τ is
  | cons m ms ih =>
    simp only [VG.Taint.checkChunks, KList.take_eq, KList.drop_eq, ← List.map_take, ← List.map_drop, ih]
    exact congrArg (Option.bind · _) (checkBlock_eraseOff τ _)

theorem check_eraseOff (τ : taint.T) (c : Prog isa) (h : VG.Taint.Hint taint.T) :
    taint.check τ (Code.eraseOff c) h = taint.check τ c h := by
  induction c generalizing τ h with
  | icall => cases h <;> rfl
  | block is => cases h <;> first | rfl | exact checkChunks_eraseOff τ is _
  | seq a b iha ihb =>
    cases h <;> first | rfl | simp only [Code.eraseOff, VG.Taint.check, iha, ihb]
  | ite c t e iht ihe =>
    cases h <;> first | rfl | simp only [Code.eraseOff, VG.Taint.check, iht, ihe]
  | loop b c ih => cases h <;> first | rfl | simp only [Code.eraseOff, VG.Taint.check, ih]
  | call n b ih => cases h <;> first | rfl | simp only [Code.eraseOff, VG.Taint.check, ih]
  | frame p b q ih => cases h <;> first | rfl | simp only [Code.eraseOff, VG.Taint.check, ih]

/-- The vector-aware analysis of `c` from that of `c'`, which is `c` without its immediates. -/
theorem isSome_check_of_eraseOff {c c' : Prog isa} (he : Code.eraseOff c = c')
    {τ : taint.T} {hc : VG.Taint.Hint taint.T} (h : (taint.check τ c' hc).isSome = true) :
    (taint.check τ c hc).isSome = true := by
  rw [← check_eraseOff, he]; exact h

end VectorTaint

/-- The analysis of `c` from that of `c'`, which is `c` without its immediates. -/
theorem Taint.isSome_check_of_eraseOff {c c' : Prog isa} (he : Code.eraseOff c = c')
    {τ : taint.T} {hc : VG.Taint.Hint taint.T} (h : (taint.check τ c' hc).isSome = true) :
    (taint.check τ c hc).isSome = true := by
  rw [← Taint.check_eraseOff, he]; exact h

end VG.AArch64
