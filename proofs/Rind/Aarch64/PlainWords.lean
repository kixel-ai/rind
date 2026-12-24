module
public import Rind.Aarch64.SailLayout
@[expose] public section

/-! `layout` appends one word at a time, which costs the kernel the square of a
block's length. Plain instructions emit one word each, whatever surrounds them,
so a straight-line block of them needs only one pass. The generated call table
uses this, so this module imports no other proof. -/

namespace ArmPilot.Routine
open VG Rind.AArch64

/-- The one word `ins` encodes to, unless it needs relocations or padding. -/
def plainWord (ins : Instr) : Option Nat :=
  match ins with
  | .vg (.adrSym ..) | .adrOffset .. | .vg (.align _) => none
  | _ => match ins.encode with
    | some [w] => if w < 2^32 then some w else none
    | _ => none

theorem plainWord_encode {ins : Instr} {w : Nat} (h : plainWord ins = some w) :
    ins.encode = some [w] ∧ w < 2^32 ∧ ∀ o acc, layoutInstr o acc ins = some (acc.1 ++ [w], acc.2) := by
  unfold plainWord at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i sym adr al _ _ enc
  split at h <;> try contradiction
  obtain rfl := Option.some.inj h
  refine ⟨enc, ‹_›, fun o (_, _) => ?_⟩
  unfold layoutInstr
  dsimp only
  split
  · exact (sym _ _ rfl).elim
  · exact (adr _ _ _ rfl).elim
  · exact (al _ rfl).elim
  · rw [enc]; rfl

theorem plain_layout {is : List Instr} {ws : List Nat} (h : is.mapM plainWord = some ws) :
    layout (.block is) 0 = some (ws, []) := by
  suffices ∀ acc : List Nat × List Reloc, is.foldlM (layoutInstr 0) acc = some (acc.1 ++ ws, acc.2) from this ([], [])
  induction is generalizing ws with
  | nil => intro acc; simp_all
  | cons ins is ih =>
    intro acc
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨w, one, vs, rest, rfl⟩ := h
    rw [List.foldlM_cons, (plainWord_encode one).2.2, Option.bind_eq_bind, Option.bind_some, ih rest]
    simp

/-- A block of plain instructions has no relocation for a call's statics to
name. A pattern in the `fun` would add a declaration of this module to every
call's type, and to what its reader must check. -/
theorem plain_loads {is : List Instr} {statics : List (String × List (BitVec 8))}
    (ok : (is.mapM plainWord).any (·.length < 2 ^ 28)) :
    (inlineObject (.block is)).emitted.any (fun o => o.1.length < 2 ^ 28 &&
      o.2.all fun r => r.addend < 2 ^ 28 && statics.any (·.1 == r.sym)) = true := by
  cases h : is.mapM plainWord with
  | none => simp [h] at ok
  | some ws => simpa [inlineObject, plain_layout h, h] using ok

end ArmPilot.Routine
