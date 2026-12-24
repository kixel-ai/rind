module
public import Rind.Aarch64.BnSqr8xDouble
@[expose] public section

/-! The pipelined square. The top scratch word is never read. The last
iteration supplies zero to the final shift, then discards the high carry. -/

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
namespace rind.aarch64.bn.sqr
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192

variable {p : Args} {u w : S} {i j r : Nat}

def scratch (p : Args) (u : S) (i j : Nat) := words u.vg.mem (low p) (8*i+j)

def chunk (p : Args) (u : S) (i : Nat) (a : Digits) (z : W) :=
  let t := scratch p u i
  finishSix (a (4*i+1)) (a (4*i+2)) (a (4*i+3)) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6) z
    (u.vg.gpr .x19) (u.vg.gpr .x20) u.vg.c

structure Ready (p : Args) (i : Nat) (a : Digits) (u : S) : Prop where
  lo : u.vg.gpr .x8 = a (4*i+1) * a (4*i+1)
  hi : u.vg.gpr .x9 = mulHi (a (4*i+1)) (a (4*i+1))
  b : u.vg.gpr .x11 = a (4*i+2)
  c : u.vg.gpr .x13 = a (4*i+3)
  x : u.vg.gpr .x15 = twice (scratch p u i 2) (scratch p u i 1)
  y : u.vg.gpr .x16 = scratch p u i 2
  z : u.vg.gpr .x17 = scratch p u i 3
  t : u.vg.gpr .x14 = scratch p u i 4

def Pair (p : Args) (i : Nat) (a : Digits) (cin : Nat) (u : S) :=
  PairSum (a (4*i)) (scratch p u i 0) (scratch p u i 1) cin
    (u.vg.gpr .x19) (u.vg.gpr .x20) u.vg.c

theorem Pair.chunk_eq {a : Digits} {cin : Nat} (h : Pair p i a cin u) (z : W) :
    let t := scratch p u i
    let out := chunk p u i a z
    out.1 + 2^512*(out.2.toNat + top z) =
      cin + 2*oct (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6) z +
        fourSquares (a (4*i)) (a (4*i+1)) (a (4*i+2)) (a (4*i+3)) :=
  finishSix_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h

theorem limbsAt_seven (s : S) (a : Addr) (i : Nat) :
    limbsAt s a i 7 = oct (words s.vg.mem a i) (words s.vg.mem a (i+1))
      (words s.vg.mem a (i+2)) (words s.vg.mem a (i+3)) (words s.vg.mem a (i+4))
      (words s.vg.mem a (i+5)) (words s.vg.mem a (i+6)) 0 := by
  rw [limbsAt, val_add _ 4 3, val_four]
  simp only [val_succ, high, oct, quad, show (0 : W).toNat = 0 from rfl,
    show val (high (high (words s.vg.mem a) i) 4) 0 = 0 from rfl]
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.one_mul, Nat.zero_add, Nat.add_zero]

namespace Origin
variable (d : Origin p)

/-- cin combines the carry from adding the previous square and the shift
bit from the previous scratch word. Both have the same weight. -/
def ShiftSum (i cin : Nat) (u : S) :=
  limbsAt u (low p) 0 (8*i) + 2^(64*(8*i)) *
    (cin + 2*limbsAt u (low p) (8*i) (2*p.k-(8*i+1))) + squares (p.a d.s) p.k =
    (val (p.a d.s) p.k)^2 + squares (p.a d.s) (4*i)

def Shifting (i : Nat) (u : S) :=
  d.Working u ∧ Ready p i (p.a d.s) u ∧ ∃ cin, Pair p i (p.a d.s) cin u ∧ d.ShiftSum i cin u

variable {d : Origin p}

theorem Cross.beginShift (h : d.Cross (p.k-8) u) (v : Width p)
    (wr : Writes p (2*p.k-8) (2*p.k) u.vg.mem w.vg.mem)
    (vec : w.vg.v = u.vg.v) (oth : others w.vg = others u.vg)
    (out : limbsAt w (low p) (2*p.k-8) 7 = diagonalHigh u.vg)
    (regs : Ready p 0 (p.a d.s) w) (pair : Pair p 0 (p.a d.s) 0 w) : d.Shifting 0 w := by
  obtain ⟨keep,_,_,sum⟩ := h
  have := v.small
  refine ⟨keep.advance wr le_rfl vec oth,regs,0,pair,?_⟩
  have pre : limbsAt w (low p) 0 (2*p.k-8) = limbsAt u (low p) 0 (2*p.k-8) :=
    val_congr fun _ _ => wr.slot _ (by omega) (by omega)
  rw [show p.k-8+8 = p.k by omega, show 2*(p.k-8)+8 = 2*p.k-8 by omega] at sum
  simp only [Sum, Nat.sub_self, show limbsAt u (low p) (2*p.k-8) 0 = 0 from rfl,
    show val (high (p.a d.s) p.k) 0 = 0 from rfl, Nat.zero_mul, Nat.add_zero,
    Nat.zero_pow (by decide : 0 < 2), Nat.mul_zero] at sum
  simp only [ShiftSum, Nat.mul_zero, Nat.zero_add, Nat.pow_zero, Nat.one_mul, squares,
    show limbsAt w (low p) 0 0 = 0 from rfl, Nat.add_zero]
  rw [show 2*p.k-1 = 2*p.k-8+7 by omega, limbsAt_add, Nat.zero_add, pre, out]
  exact sum

theorem Shifting.step (h : d.Shifting i u) (hi : 8*i+16 ≤ 2*p.k)
    (wr : Writes p (8*i) (8*i+8) u.vg.mem w.vg.mem)
    (vec : w.vg.v = u.vg.v) (oth : others w.vg = others u.vg)
    (regs : Ready p (i+1) (p.a d.s) w)
    (out : limbsAt w (low p) (8*i) 8 = (chunk p u i (p.a d.s) (scratch p u i 7)).1)
    (next : Pair p (i+1) (p.a d.s)
      ((chunk p u i (p.a d.s) (scratch p u i 7)).2.toNat + top (scratch p u i 7)) w) :
    d.Shifting (i+1) w := by
  obtain ⟨keep,_,cin,pair,sum⟩ := h
  refine ⟨keep.advance wr (by omega) vec oth,regs,_,next,?_⟩
  have eq := pair.chunk_eq (scratch p u i 7)
  simp only [scratch,Nat.add_zero,fourSquares] at eq
  unfold scratch at out
  rw [← limbsAt_oct, ← out] at eq
  have pre : limbsAt w (low p) 0 (8*i) = limbsAt u (low p) 0 (8*i) :=
    val_congr fun _ _ => wr.slot _ (by omega) (by omega)
  have tail : limbsAt w (low p) (8*i+8) (2*p.k-(8*i+8+1)) =
      limbsAt u (low p) (8*i+8) (2*p.k-(8*i+8+1)) :=
    val_congr fun _ _ => wr.slot _ (by omega) (by omega)
  unfold ShiftSum at sum ⊢
  rw [show 2*p.k-(8*i+1) = 8+(2*p.k-(8*i+8+1)) by omega,
    limbsAt_add u (low p) (8*i)] at sum
  rw [Nat.mul_succ 8 i,Nat.mul_succ 4 i,limbsAt_add,Nat.zero_add,pre,tail,pow_word,squares_four, show 2*(4*i) = 8*i by omega]
  unfold scratch
  linear_combination sum + 2^(64*(8*i)) * eq

theorem Shifting.finish (h : d.Shifting i u) (hi : 4*i+4 = p.k)
    (wr : Writes p (2*p.k-8) (2*p.k) u.vg.mem w.vg.mem)
    (out : limbsAt w (low p) (8*i) 8 = (chunk p u i (p.a d.s) 0).1) :
    limbsAt w (low p) 0 (2*p.k) = (val (p.a d.s) p.k)^2 := by
  obtain ⟨_,_,cin,pair,sum⟩ := h
  have eq := pair.chunk_eq 0
  simp only [scratch,Nat.add_zero,fourSquares] at eq
  rw [← limbsAt_seven, ← out] at eq
  have pre : limbsAt w (low p) 0 (8*i) = limbsAt u (low p) 0 (8*i) :=
    val_congr fun _ _ => wr.slot _ (by omega) (by omega)
  have full : limbsAt w (low p) 0 (2*p.k) + 2^(64*(2*p.k)) *
      ((chunk p u i (p.a d.s) 0).2.toNat + top 0) = (val (p.a d.s) p.k)^2 := by
    unfold ShiftSum at sum
    rw [show 2*p.k-(8*i+1) = 7 by omega, ← hi, squares_four] at sum
    rw [show 2*p.k = 8*i+8 by omega, limbsAt_add, Nat.zero_add, pre, pow_word, ← hi]
    linear_combination sum + 2^(64*(8*i)) * eq
  have bound : (val (p.a d.s) p.k)^2 < 2^(64*(2*p.k)) := by
    rw [show 64*(2*p.k) = 64*p.k*2 by omega, Nat.pow_mul]
    exact Nat.pow_lt_pow_left (val_lt ..) (by decide)
  exact (Nat.mod_eq_of_lt (val_lt (high (words w.vg.mem (low p)) 0) (2*p.k))).symm.trans
    (by rw [← full] at bound ⊢; rw [← Nat.mod_eq_of_lt bound, Nat.add_mul_mod_self_left]; rfl)

end Origin
end rind.aarch64.bn.sqr
