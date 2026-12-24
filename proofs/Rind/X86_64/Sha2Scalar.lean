module
public import Rind.X86_64.Sha2Pass
import VerifiedGarbage.Proof.Framework.AddrArith
@[expose] public section

/-! # The common scalar SHA-256 and SHA-512 round invariant -/

open VG VG.X86_64 Rind.X86_64.Sha2 rind.x86_64.asm rind.spec

namespace rind.x86_64.sha2asm

/-- The two word widths select the program, table and FIPS recurrence together. -/
inductive Scalar : Nat → Type
  | sha256 : Scalar 32
  | sha512 : Scalar 64

namespace Scalar

abbrev Block (n : Nat) := List (BitVec n)

variable {n : Nat}

def path : Scalar n → Path
  | .sha256 => .scalar256
  | .sha512 => .scalar512

def count : Scalar n → Nat
  | .sha256 => 3
  | .sha512 => 4

def schedule : Scalar n → Block n → Block n
  | .sha256 => spec.sha256.schedule
  | .sha512 => fips512.schedule

def step : Scalar n → Block n → Block n → Nat → Block n
  | .sha256 => sha256_rounds.sha256Round
  | .sha512 => sha512_rounds.sha512Round

def k : Scalar n → Nat → BitVec n
  | .sha256 => k256
  | .sha512 => k512

def swap : Scalar n → BitVec n → BitVec n
  | .sha256 => bswap32
  | .sha512 => bswap64

def work (a : Scalar n) (M H : Block n) (t : Nat) :=
  (List.range t).foldl (a.step (a.schedule M)) H

def key (base : Addr) (n t : Nat) :=
  base + BitVec.ofNat 64 (n/8*t + 16*(t/(128/n)))

def stride (n i : Nat) : Nat :=
  if (i+1) % (128/n) = 0 then n/8+16 else n/8

def region (sp : Addr) (n : Nat) : Region := ⟨sp, 16*(n/8)⟩

def scratch (n : Nat) (s : S) (i : Nat) :=
  word n s (tmp i) = word n s (r i 1) ^^^ word n s (r i 2)

theorem width (a : Scalar n) : n = 32 ∨ n = 64 := by cases a <;> simp

theorem key_next (a : Scalar n) (base : Addr) (b : Nat) (i : Fin 16) :
    key base n (16*b+i.val) + BitVec.ofInt 64 (stride n i) = key base n (16*b+(i.val+1)) := by
  rw [key, key, BitVec.ofInt_natCast, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  cases a <;> simp only [stride, Nat.reduceDiv] <;> split <;> omega

theorem core (a : Scalar n) (s : S) (i : Fin 16) (t : Nat) (W : Block n)
    (ht : t < 16*(a.count+1)) (h : ready n s i) (hw : word n s .r12 = W[t]!)
    (hs : InRegions s.vg.wr (atWord (s.vg.gpr .rsp) n i) (n/8))
    (hk : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rbp) (n/8))
    (hc : (s.vg.mem.writeW (atWord (s.vg.gpr .rsp) n i) W[t]!).readW (s.vg.gpr .rbp) n = a.k t) :
    ∃ u, Runs (scalarCore a.path i) s u ∧
      entering n u (i.val+1) = a.step W (working n s i) t ∧ scratch n u (i.val+1) ∧
      u.vg.mem = s.vg.mem.writeW (atWord (s.vg.gpr .rsp) n i) W[t]! ∧
      u.vg.gpr .rbp = s.vg.gpr .rbp + BitVec.ofInt 64 (stride n i) ∧ context u = context s := by
  have eq : atWord (s.vg.gpr .rsp) n i = slot s (n/8) i := by simp only [atWord, slot, BitVec.ofInt_natCast]
  rw [eq] at hs hc ⊢
  cases a
  · obtain ⟨u, he, hp, hx, hm, sp, si, bp, rd, wr, sym, lo⟩ := core256 s i t W ht h hw hs hk hc
    exact ⟨u, ⟨_, he⟩, (entering_next _ u i).trans hp, hx, hm, bp,
      by simp only [context, sp, si, rd, wr, sym, lo]⟩
  · obtain ⟨u, he, hp, hx, hm, sp, si, bp, rd, wr, sym, lo⟩ := core512 s i t W ht h hw hs hk hc
    exact ⟨u, ⟨_, he⟩, (entering_next _ u i).trans hp, hx, hm, bp,
      by simp only [context, sp, si, rd, wr, sym, lo]⟩

theorem expand_run (a : Scalar n) (s : S) (i : Fin 16) (t : Nat) (M : Block n)
    (ht : t+i.val < 16*a.count) (hm : M.length = 16)
    (h : Window (a.schedule M) t i (s.vg.gpr .rsp) s.vg.mem) (hx : scratch n s i)
    (hs : ∀ d, InRegions (s.vg.rd ++ s.vg.wr) (ringSlot s n i d) (n/8)) :
    ∃ u, Runs (expand a.path i) s u ∧ ready n u i ∧ working n u i = entering n s i ∧
      word n u .r12 = (a.schedule M)[t+i.val+16]! ∧ u.vg.mem = s.vg.mem ∧
      u.vg.gpr .rbp = s.vg.gpr .rbp ∧ context u = context s := by
  cases a
  · obtain ⟨u, he, hr, hw, hv, mem, sp, si, bp, rd, wr, sym, lo⟩ := expand256_run s i t M ht hm h hx hs
    exact ⟨u, ⟨_, he⟩, hr, hw, hv, mem, bp, by simp only [context, sp, si, rd, wr, sym, lo]⟩
  · obtain ⟨u, he, hr, hw, hv, mem, sp, si, bp, rd, wr, sym, lo⟩ := expand512_run s i t M ht hm h hx hs
    exact ⟨u, ⟨_, he⟩, hr, hw, hv, mem, bp, by simp only [context, sp, si, rd, wr, sym, lo]⟩

def initial (p : Path) (i : Nat) : List Ins :=
  [mov p .r12 (.mem (m .rsi (p.bytes*i))), mov p .r13 (.reg (r i 4)), mov p .r14 (.reg (r i 0)),
   .vg (if p = .scalar512 then .bswap .r12 else .bswap32 .r12)]

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

theorem initial_run (a : Scalar n) (s : S) (i : Fin 16) (M : Block n)
    (hm : M.length = 16) (hx : scratch n s i)
    (hs : InRegions (s.vg.rd ++ s.vg.wr) (atWord (s.vg.gpr .rsi) n i) (n/8))
    (hw : a.swap (s.vg.mem.readW (atWord (s.vg.gpr .rsi) n i) n) = M[i.val]!) :
    ∃ u, execBlock I (initial a.path i) s = some (u, [.addr (atWord (s.vg.gpr .rsi) n i)]) ∧
      ready n u i ∧ working n u i = working n s i ∧ word n u .r12 = (a.schedule M)[i.val]! ∧
      u.vg.mem = s.vg.mem ∧ u.vg.gpr .rbp = s.vg.gpr .rbp ∧ context u = context s := by
  have he : (a.schedule M)[i.val]! = M[i.val]! := by
    cases a
    · exact sha256_rounds.schedule_lt _ hm _ i.isLt
    · exact sha512_rounds.schedule_lt _ hm _ i.isLt
  rw [he]
  have eq : atWord (s.vg.gpr .rsi) n i = s.vg.gpr .rsi + BitVec.ofInt 64 ↑(n/8*i.val) :=
    by simp only [atWord, BitVec.ofInt_natCast]
  rw [eq] at hs hw ⊢
  cases a <;> simp only [swap, scratch, word, BitVec.setWidth_eq, Nat.reduceDiv] at hs hw hx <;>
    simp only [initial, path, reduceCtorEq, ↓reduceIte, context, Prod.mk.injEq] <;>
    sha_core i [ready, hw, hx]

theorem complete (a : Scalar n) (s : S) (i : Fin 16) (hx : scratch n s (i.val+1)) :
    ∃ u, execBlock I [alu a.path .add (r i 7) (.reg .r14)] s = some (u, []) ∧
      working n u (i.val+1) = entering n s (i.val+1) ∧ scratch n u (i.val+1) ∧
      u.vg.mem = s.vg.mem ∧ u.vg.gpr .rbp = s.vg.gpr .rbp ∧ context u = context s := by
  have rot : ∀ j : Fin 16, r (j.val+1) 0 = r j 7 := by decide +kernel
  cases a <;> simp only [scratch, word, BitVec.setWidth_eq] at hx <;>
    simp only [path, context, Prod.mk.injEq] <;> sha_core i [entering, scratch, rot i, hx]

end Scalar
end rind.x86_64.sha2asm
