module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Argon2Avx512Stack
public import Rind.X86_64.Argon2Avx512Loops
@[expose] public section

open VG VG.X86_64 Rind.X86_64.Argon2Avx512 rind.x86_64.asm
open Rind.Argon2.Avx512 rind.argon2.low.generic.argon2
namespace rind.x86_64.argon2avx512asm

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

variable {s t u : S} {x y : Argon2Block} {out : Option Argon2Block}

theorem Steps.prepend {p q r : Prog I} (a : Steps (.seq p q) s t) (b : Steps r t u) :
    Steps (.seq p (.seq q r)) s u := by
  obtain ⟨_, run⟩ := a
  cases run with
  | seq first second => exact Steps.seq ⟨_, first⟩ (Steps.seq ⟨_, second⟩ b)

theorem saved_rbp (h : Layout s x y out) (rs : Away (entered s) t (base s) 2048)
    (ds : Away t u (s.vg.gpr .rdi) 1024) : u.vg.mem.readW (fp s) 64 = s.vg.gpr .rbp := by
  have sp := space_of h
  have hc : Region.Contains ⟨fp s,8⟩ (fp s) 8 := by simp [Region.Contains]
  have intact (a : Addr) (ha : Region.Contains ⟨fp s,8⟩ a 1) :
      u.vg.mem a = (entered s).vg.mem a := by
    have ha' : (a - fp s).toNat < 8 := ha
    have scratch : 2048 ≤ (a - base s).toNat := by
      have := sp.size; have := sp.pad; have := sp.top
      bv_omega
    have dst : 1024 ≤ (a - s.vg.gpr .rdi).toNat := by
      apply rind.asm.outside
      intro hd
      apply h.apart .rdi (by decide) a hd
      have := in_frame sp a ha'
      simp only [Region.Contains]
      omega
    exact (ds a dst).trans (rs a scratch)
  unfold Mem.readW
  rw [rind.asm.read_in hc intact]
  exact Mem.readW_writeW_self64 s.vg.mem (fp s) (s.vg.gpr .rbp)

theorem frame (h : Layout s x y out) (f : Fixed (entered s) u)
    (rs : Away (entered s) t (base s) 2048) (ds : Away t u (s.vg.gpr .rdi) 1024) :
    Preserved s (popped s u) := by
  have sp := space_of h
  refine ⟨?_, h.stack.symm, f.rd, f.mxcsr, f.lo, ?_⟩
  · intro r hr
    simp at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rfl
    · exact f.regs .rbx (by decide)
    · exact f.regs .r12 (by decide)
    · exact f.regs .r13 (by decide)
    · exact f.regs .r14 (by decide)
    · exact f.regs .r15 (by decide)
    · rfl
  · intro a ha
    have hs := rind.asm.outside (ha ⟨base s,depth s⟩ (by simp))
    have hd := rind.asm.outside (ha ⟨s.vg.gpr .rdi,1024⟩ (by simp))
    have hp : 8 ≤ (a - fp s).toNat := by
      by_contra! hlt
      exact (Nat.not_lt.mpr hs) (in_frame sp a hlt)
    have hr : 2048 ≤ (a - base s).toNat := by
      have := sp.top; have := sp.pad; have := sp.size
      unfold depth at hs
      omega
    rw [popped_mem sp u a hs, ds a hd, rs a hr, pushed_mem s a hp]

/-- Both public modes execute the complete linked program, preserving the
SysV frame and producing RFC 9106 G, XORed into the old block on later passes. -/
theorem correct (h : Layout s x y out) :
    ∃ tr u, Exec I prog s tr u ∧ Preserved s u ∧
      blockAt u.vg.mem (s.vg.gpr .rdi) = load (result x y out) := by
  have inp : Inputs (entered s) x y out :=
    ⟨bounds h, (input_unchanged h .rsi (by decide)).trans h.xBytes,
      (input_unchanged h .rdx (by decide)).trans h.yBytes,
      fun old e => (input_unchanged h .rdi (by decide)).trans (h.oldBytes old e), h.mode⟩
  obtain ⟨t, rowRun, rows⟩ := rows_loop inp
  obtain ⟨u, colRun, cols⟩ := columns_loop inp.toBounds rows
  have f := rows.toFixed.trans cols.toFixed
  have di : t.vg.gpr .rdi = s.vg.gpr .rdi := rows.regs .rdi (by decide)
  have rs : Away (entered s) t (base s) 2048 := rows.away
  have ds : Away t u (s.vg.gpr .rdi) 1024 := by rw [← di]; exact cols.away
  have sp := space_of h
  have finish := (dealloc sp f).append (pop_run sp (saved_rbp h rs ds))
  obtain ⟨tr, run⟩ := (init_ok h).steps.seq (rowRun.prepend (colRun.prepend finish.steps))
  refine ⟨tr, popped s u, run, frame h f rs ds, ?_⟩
  have sep : Region.Disjoint ⟨s.vg.gpr .rdi,1024⟩ ⟨base s,depth s⟩ := by
    intro a ha hc
    apply h.apart .rdi (by decide) a ha
    simp only [Region.Contains] at hc ⊢
    omega
  funext k
  apply ((popped_mem sp u).cell_eq sep k.val (by omega)).trans
  rw [← di]
  exact cols.done k (by simp [owner]; omega)

end rind.x86_64.argon2avx512asm
