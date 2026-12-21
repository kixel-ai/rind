module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Argon2Avx512Groups
@[expose] public section

open VG VG.X86_64 Rind.X86_64.Argon2Avx512 rind.x86_64.asm
open Rind.Argon2 Rind.Argon2.Avx512 rind.argon2.low.generic.argon2
namespace rind.x86_64.argon2avx512asm

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def ops (col : Bool) : List ZOp :=
  if col then Rind.X86_64.Argon2Avx512.columns else Rind.X86_64.Argon2Avx512.rows

def permuted (col : Bool) (b : Argon2Block) :=
  (List.range 8).foldl (if col then columnStep else rowStep) b

def vectorGroup (col : Bool) (w : Vectors) (i : Fin 2) :=
  if col then readColumns w i else readRows w i

theorem registers_iff (s : S) (col : Bool) (w : Vectors) (i : Fin 2) :
    readRegs s.vg = vectorGroup col w i ↔ ∀ j, value s j = w (ix col i j) := by
  constructor
  · intro h j
    cases col <;> simp only [vectorGroup, readRegs, readColumns, readRows,
      Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
    all_goals
      obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h
      fin_cases j
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact h6
      · exact h7
  · intro h
    cases col <;> simp only [vectorGroup, readRegs, readColumns, readRows,
      Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] <;>
      exact ⟨h 0,h 1,h 2,h 3,h 4,h 5,h 6,h 7⟩

def after (col : Bool) (t : S) : S := {t with vg := run (ops col) t.vg}

/-- No EVEX.512 register instruction touches the scalar state or memory. -/
private theorem keeps_step (op : ZOp) (t : S) :
    let u : S := {t with vg := op.exec t.vg}
    Fixed t u ∧ u.vg.gpr .rax = t.vg.gpr .rax ∧ u.vg.mem = t.vg.mem := by
  cases op <;> exact ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

private theorem keeps_run (os : List ZOp) (t : S) :
    let u : S := {t with vg := run os t.vg}
    Fixed t u ∧ u.vg.gpr .rax = t.vg.gpr .rax ∧ u.vg.mem = t.vg.mem := by
  induction os generalizing t with
  | nil => exact ⟨Fixed.refl t, rfl, rfl⟩
  | cons op os ih =>
    obtain ⟨a,b,c⟩ := keeps_step op t
    obtain ⟨d,e,f⟩ := ih {t with vg := op.exec t.vg}
    exact ⟨a.trans d, e.trans b, f.trans c⟩

theorem round_fixed (col : Bool) (t : S) : Fixed t (after col t) ∧
    (after col t).vg.gpr .rax = t.vg.gpr .rax ∧ (after col t).vg.mem = t.vg.mem :=
  keeps_run (ops col) t

theorem rounds {s t : S} (col : Bool) (i : Fin 2) (a : At s (pos col i) t)
    (x : Argon2Block) (h : ∀ j, value t j = load x (ix col i j)) :
    ∃ u, Block ((ops col).map z) t u ∧ At s (pos col i) u ∧ u.vg.mem = t.vg.mem ∧
      ∀ j, value u j = load (permuted col x) (ix col i j) := by
  obtain ⟨f, e, mem⟩ := round_fixed col t
  refine ⟨after col t, ⟨[], run_exec _ _⟩, a.keep f e, mem, (registers_iff _ _ _ _).mp ?_⟩
  have r := (registers_iff _ _ _ _).mpr h
  cases col
  · obtain ⟨u, exec, post⟩ := row_block t x i r
    have eq := exec_det exec (Exec.block (run_exec Rind.X86_64.Argon2Avx512.rows t))
    rw [eq.2] at post
    exact post
  · obtain ⟨u, exec, post⟩ := column_block t x i r
    have eq := exec_det exec (Exec.block (run_exec Rind.X86_64.Argon2Avx512.columns t))
    rw [eq.2] at post
    exact post

end rind.x86_64.argon2avx512asm
