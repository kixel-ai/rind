module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Argon2Avx2Groups
@[expose] public section

open VG VG.X86_64 Rind.X86_64.Argon2Avx2 rind.x86_64.asm
open Rind.Argon2 Rind.Argon2.Avx2 rind.argon2.low.generic.argon2
namespace rind.x86_64.argon2avx2asm

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def ops (col : Bool) : List VOp :=
  if col then Rind.X86_64.Argon2Avx2.columns else Rind.X86_64.Argon2Avx2.rows

def permuted (col : Bool) (b : Argon2Block) :=
  (List.range 8).foldl (if col then columnStep else rowStep) b

def vectorGroup (col : Bool) (w : Vectors) (i : Fin 4) :=
  if col then readColumns w i else inOrder (readRows w i)

theorem registers_iff (s : S) (col : Bool) (w : Vectors) (i : Fin 4) :
    readRegs s.vg = vectorGroup col w i ↔ ∀ j, value s j = w (ix col i j) := by
  constructor
  · intro h j
    cases col <;> simp only [vectorGroup, readRegs, readColumns, readRows, inOrder,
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
    cases col <;> simp only [vectorGroup, readRegs, readColumns, readRows, inOrder,
      Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] <;>
      exact ⟨h 0,h 1,h 2,h 3,h 4,h 5,h 6,h 7⟩

def after (col : Bool) (t : S) : S := {t with vg := run (ops col) t.vg}

private def keepsMasks : VOp → Bool
  | .vbin _ .l256 d .. | .vmovdqa .l256 d .. | .vpshufd .l256 d ..
  | .vpblendd .l256 d .. | .vpermq d .. | .vshift _ .l256 d .. =>
    d != .xmm10 && d != .xmm11
  | _ => false

private theorem keeps_step (op : VOp) (t : S) (ok : keepsMasks op = true) :
    let u : S := {t with vg := op.exec t.vg}
    Fixed t u ∧ u.vg.gpr .rax = t.vg.gpr .rax ∧ u.vg.mem = t.vg.mem := by
  unfold keepsMasks at ok
  split at ok <;> try contradiction
  all_goals
    simp only [Bool.and_eq_true, bne_iff_ne] at ok
    refine ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩, rfl, rfl⟩ <;>
      simp [VOp.exec, VG.X86_64.State.ymm, VG.X86_64.State.setV, ok.1.symm, ok.2.symm]

private theorem keeps_run (os : List VOp) (t : S) (ok : os.all keepsMasks = true) :
    let u : S := {t with vg := run os t.vg}
    Fixed t u ∧ u.vg.gpr .rax = t.vg.gpr .rax ∧ u.vg.mem = t.vg.mem := by
  induction os generalizing t with
  | nil => exact ⟨Fixed.refl t, rfl, rfl⟩
  | cons op os ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    obtain ⟨a,b,c⟩ := keeps_step op t ok.1
    obtain ⟨d,e,f⟩ := ih {t with vg := op.exec t.vg} ok.2
    exact ⟨a.trans d, e.trans b, f.trans c⟩

theorem round_fixed (col : Bool) (t : S) : Fixed t (after col t) ∧
    (after col t).vg.gpr .rax = t.vg.gpr .rax ∧ (after col t).vg.mem = t.vg.mem := by
  exact keeps_run (ops col) t (by cases col <;> decide +kernel)

theorem rounds {s t : S} (b : Bounds s) (col : Bool) (i : Fin 4) (a : At s (pos col i) t)
    (x : Argon2Block) (h : ∀ j, value t j = load x (ix col i j)) :
    ∃ u, Block ((ops col).map v) t u ∧ At s (pos col i) u ∧ u.vg.mem = t.vg.mem ∧
      ∀ j, value u j = load (permuted col x) (ix col i j) := by
  obtain ⟨f, e, mem⟩ := round_fixed col t
  refine ⟨after col t, ⟨[], run_exec _ _⟩, a.keep f e, mem, (registers_iff _ _ _ _).mp ?_⟩
  have r := (registers_iff _ _ _ _).mpr h
  have h24 := a.m24.trans b.m24
  have h16 := a.m16.trans b.m16
  cases col
  · obtain ⟨u, exec, post⟩ := row_block t x i h24 h16 r
    have eq := exec_det exec (Exec.block (run_exec Rind.X86_64.Argon2Avx2.rows t))
    rw [eq.2] at post
    exact post
  · obtain ⟨u, exec, post⟩ := column_block t x i h24 h16 r
    have eq := exec_det exec (Exec.block (run_exec Rind.X86_64.Argon2Avx2.columns t))
    rw [eq.2] at post
    exact post

end rind.x86_64.argon2avx2asm
