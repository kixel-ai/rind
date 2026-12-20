module
public import Rind.Aarch64.BnSqr8xTail
@[expose] public section

/-! Registers and memory shared by the two subtraction and selection paths. -/

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
namespace rind.aarch64.bn.sqr
set_option exponentiation.threshold 512

variable {p : Args}

/-- The original state and the extended candidate, including the extra carry word. -/
structure Target (p : Args) where
  s : S
  t : Digits
  layout : Layout p

namespace Target
variable (d : Target p)
abbrev n := p.n d.s
abbrev result := chosen d.t d.n p.k
abbrev delta := diff d.t d.n

def Intact (u : S) := u.vg.v = d.s.vg.v ∧ others u.vg = others d.s.vg ∧ Protected p d.s u.vg.mem

def Ready (u : S) := d.Intact u ∧ u.vg.gpr .x30 = d.s.vg.gpr .x30 ∧ Prefix u.vg.mem p.z d.result p.k

def Upper (i : Nat) (m : Mem) := ∀ j, i ≤ j → j < p.k → m.read (ptr (low p) (p.k+j)) 8 = d.t j

def Long (u : S) := d.Intact u ∧ d.Upper 0 u.vg.mem ∧ u.vg.gpr .x30 = d.t p.k ∧
  acc8 u.vg = val d.t 8 ∧ factor u.vg = val d.n 8

def Short (u : S) := d.Intact u ∧ bit u.vg.c = d.t 8 ∧
  acc8 u.vg = val d.t 8 ∧ factor u.vg = val d.n 8

/-- Two difference limbs are already computed at the top of each eight-word pass. -/
structure SubData (i : Nat) (u : S) : Prop where
  intact : d.Intact u
  upper : d.Upper 0 u.vg.mem
  top : u.vg.gpr .x30 = d.t p.k
  out : Prefix u.vg.mem p.z d.delta i
  regs : u.vg.gpr .x14 = d.delta i ∧ u.vg.gpr .x15 = d.delta (i+1) ∧
    u.vg.c = !(borrow d.t d.n (i+2)) ∧
    u.vg.gpr .x21 = d.t (i+2) ∧ u.vg.gpr .x22 = d.t (i+3) ∧
    u.vg.gpr .x23 = d.t (i+4) ∧ u.vg.gpr .x24 = d.t (i+5) ∧
    u.vg.gpr .x25 = d.t (i+6) ∧ u.vg.gpr .x26 = d.t (i+7) ∧
    u.vg.gpr .x8 = d.n (i+2) ∧ u.vg.gpr .x9 = d.n (i+3) ∧
    u.vg.gpr .x10 = d.n (i+4) ∧ u.vg.gpr .x11 = d.n (i+5) ∧
    u.vg.gpr .x12 = d.n (i+6) ∧ u.vg.gpr .x13 = d.n (i+7)

/-- The copy head preloads the first four upper words and leaves them in
scratch. Each loop iteration loads and clears the next four upper words. -/
structure CopyData (i : Nat) (u : S) : Prop where
  intact : d.Intact u
  ret : u.vg.gpr .x30 = d.s.vg.gpr .x30
  upper : d.Upper (i+4) u.vg.mem
  out : Prefix u.vg.mem p.z d.result i
  rest : Suffix u.vg.mem p.z d.delta (i+4) p.k
  regs : u.vg.c = noBorrow d.t d.n p.k ∧
    u.vg.gpr .x19 = d.t i ∧ u.vg.gpr .x20 = d.t (i+1) ∧
    u.vg.gpr .x21 = d.t (i+2) ∧ u.vg.gpr .x22 = d.t (i+3) ∧
    u.vg.gpr .x6 = d.delta i ∧ u.vg.gpr .x7 = d.delta (i+1) ∧
    u.vg.gpr .x8 = d.delta (i+2) ∧ u.vg.gpr .x9 = d.delta (i+3)

end Target

theorem oct_words {a b c d e f g h : W} {t : Digits} (eq : oct a b c d e f g h = val t 8) :
    a = t 0 ∧ b = t 1 ∧ c = t 2 ∧ d = t 3 ∧ e = t 4 ∧ f = t 5 ∧ g = t 6 ∧ h = t 7 := by
  rw [val_add t 4 4, val_four, val_four] at eq
  simp only [oct, quad, high, Nat.reduceAdd, Nat.reduceMul] at eq
  repeat' apply And.intro
  all_goals apply BitVec.eq_of_toNat_eq; omega

end rind.aarch64.bn.sqr
