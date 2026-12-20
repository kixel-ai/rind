module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Argon2Ssse3Groups
public import Rind.Argon2Ssse3.Block
@[expose] public section

open VG VG.X86_64 Rind.X86_64.Argon2Ssse3 rind.x86_64.asm
open Rind.Argon2 Rind.Argon2.Ssse3 rind.argon2.low.generic.argon2
namespace rind.x86_64.argon2ssse3asm

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def permuted (col : Bool) (b : Argon2Block) :=
  (List.range 8).foldl (if col then columnStep else rowStep) b

def vectorGroup (col : Bool) (w : Vectors) (i : Fin 8) : Registers :=
  let f := fun j => w (ix col i j)
  (f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7)

theorem registers_iff (s : S) (col : Bool) (w : Vectors) (i : Fin 8) :
    readRegs s.vg = vectorGroup col w i ↔ ∀ j, value s j = w (ix col i j) := by
  simp only [vectorGroup, readRegs, Prod.mk.injEq]
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
  · exact fun h => ⟨h 0,h 1,h 2,h 3,h 4,h 5,h 6,h 7⟩

theorem group_load (col : Bool) (b : Argon2Block) (i : Fin 8) :
    vectorGroup col (load b) i =
      Ssse3.line ((if col then column else row) b i.val) := by
  cases col <;> simp (disch := decide) only [vectorGroup, Ssse3.line, load,
    Bool.false_eq_true, ↓reduceIte, row_word, column_word]
  all_goals fin_cases i <;> rfl

def after (t : S) : S := {t with vg := run roundOps t.vg}

private def keepsMasks : XOp → Bool
  | .bin _ d .. | .pshufd d .. | .palignr d .. | .shift _ d .. =>
    d != .xmm10 && d != .xmm11
  | _ => false

private theorem keeps_step (op : XOp) (t : S) (ok : keepsMasks op = true) :
    let u : S := {t with vg := op.exec t.vg}
    Fixed t u ∧ u.vg.gpr .rax = t.vg.gpr .rax ∧ u.vg.mem = t.vg.mem := by
  unfold keepsMasks at ok
  split at ok <;> try contradiction
  all_goals
    simp only [Bool.and_eq_true, bne_iff_ne] at ok
    refine ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩, rfl, rfl⟩ <;>
      simp [XOp.exec, VG.X86_64.State.setXmm, ok.1.symm, ok.2.symm]

private theorem keeps_run (os : List XOp) (t : S) (ok : os.all keepsMasks = true) :
    let u : S := {t with vg := run os t.vg}
    Fixed t u ∧ u.vg.gpr .rax = t.vg.gpr .rax ∧ u.vg.mem = t.vg.mem := by
  induction os generalizing t with
  | nil => exact ⟨Fixed.refl t, rfl, rfl⟩
  | cons op os ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    obtain ⟨a,b,c⟩ := keeps_step op t ok.1
    obtain ⟨d,e,f⟩ := ih {t with vg := op.exec t.vg} ok.2
    exact ⟨a.trans d, e.trans b, f.trans c⟩

theorem round_fixed (t : S) : Fixed t (after t) ∧
    (after t).vg.gpr .rax = t.vg.gpr .rax ∧ (after t).vg.mem = t.vg.mem := by
  exact keeps_run roundOps t (by decide +kernel)

theorem rounds {s t : S} (b : Bounds s) (col : Bool) (i : Fin 8) (a : At s (pos col i) t)
    (x : Argon2Block) (h : ∀ j, value t j = load x (ix col i j)) :
    ∃ u, Block (roundOps.map Rind.X86_64.Argon2Ssse3.x) t u ∧ At s (pos col i) u ∧ u.vg.mem = t.vg.mem ∧
      ∀ j, value u j = load (permuted col x) (ix col i j) := by
  obtain ⟨f, e, mem⟩ := round_fixed t
  refine ⟨after t, ⟨[], run_exec _ _⟩, a.keep f e, mem, (registers_iff _ _ _ _).mp ?_⟩
  have r := (registers_iff _ _ _ _).mpr h
  have h24 := a.m24.trans b.m24
  have h16 := a.m16.trans b.m16
  change readRegs (run roundOps t.vg) = _
  rw [round_spec _ h24 h16, r, group_load, line_spec, group_load]
  cases col
  · exact congrArg Ssse3.line (rows_permute x i.val (by omega)).symm
  · exact congrArg Ssse3.line (columns_permute x i.val (by omega)).symm

end rind.x86_64.argon2ssse3asm
