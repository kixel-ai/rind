module
public import RindIsa.X86_64.RsazSqr
public import Rind.X86_64.RsazProd
public import Rind.X86_64.RsazMulCopy
@[expose] public section

/-!
# Running `rsaz_1024_sqr_avx2`'s blocks symbolically

What the generated block lemmas (`admin/gen-rsaz-sqr`) share. Unlike the
product's blocks, the square's read memory they wrote earlier in the same
block: the stack's columns, the doubled rows and the input all sit apart
from each store, which the lemmas below let `simp` see through, one store
at a time. Every address stays a base plus a literal offset, zero
included, so a single hypothesis per base covers each read and region.
-/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz

namespace rind.x86_64.rsaz_sqr

/-- A quadword read past a 32-byte store at another offset from the same base. -/
theorem rd_apart (m : Mem) (b : Addr) (x o : Nat) (v : BitVec 256) (h : x + 32 ≤ o ∨ o + 8 ≤ x)
    (hx : x + 32 ≤ 18446744073709551616) (ho : o + 8 ≤ 18446744073709551616) :
    (m.writeW (b + BitVec.ofNat 64 x) v).readW (b + BitVec.ofNat 64 o) 64 =
      m.readW (b + BitVec.ofNat 64 o) 64 :=
  readW_writeW_apart m b x o v 64 h (by norm_num) (by norm_num) hx ho

/-- A quadword read past a 32-byte store from another base, apart from it. -/
theorem rd_sep (m : Mem) (a b : Addr) (v : BitVec 256) (h : 32 ≤ (b - a).toNat ∧ 8 ≤ (a - b).toNat) :
    (m.writeW a v).readW b 64 = m.readW b 64 :=
  readW_writeW_disj m a b v 64 h

/-- A quadword read back from a 32-byte store at the same base. -/
theorem rd_own (m : Mem) (b : Addr) (x o : Nat) (v : BitVec 256) (h1 : x ≤ o) (h2 : o + 8 ≤ x + 32)
    (h3 : (o - x) % 8 = 0) :
    (m.writeW (b + BitVec.ofNat 64 x) v).readW (b + BitVec.ofNat 64 o) 64 = qword256 v ((o - x) / 8) := by
  rw [show b + BitVec.ofNat 64 o = b + BitVec.ofNat 64 x + BitVec.ofNat 64 (8 * ((o - x) / 8)) by
    rw [off_off]; congr 2; omega]
  exact readW_writeW256 m _ v _ (by omega)

/-- `rd_sep`'s condition for two offsets from one base, which `rd_apart` also covers: `simp` may try either. -/
theorem sep_same (b : Addr) (x o : Nat) (h : x + 32 ≤ o ∨ o + 8 ≤ x) (hx : x + 32 ≤ 18446744073709551616)
    (ho : o + 8 ≤ 18446744073709551616) :
    32 ≤ (b + BitVec.ofNat 64 o - (b + BitVec.ofNat 64 x)).toNat ∧
      8 ≤ (b + BitVec.ofNat 64 x - (b + BitVec.ofNat 64 o)).toNat := by
  have e1 : (BitVec.ofNat 64 x).toNat = x := by rw [BitVec.toNat_ofNat]; omega
  have e2 : (BitVec.ofNat 64 o).toNat = o := by rw [BitVec.toNat_ofNat]; omega
  constructor <;> bv_omega

/-- Two 32-byte stores' regions, `X`'s `x` bytes on and `Y`'s `o` bytes on. -/
abbrev Apart32 (X Y : Addr) (lx ly : Nat) : Prop :=
  ∀ x o, x + 32 ≤ lx → o + 8 ≤ ly →
    32 ≤ (Y + BitVec.ofNat 64 o - (X + BitVec.ofNat 64 x)).toNat ∧
      8 ≤ (X + BitVec.ofNat 64 x - (Y + BitVec.ofNat 64 o)).toNat

/-- A quadword read from `Y`'s region past a 32-byte store into `X`'s. As a `simp`
lemma it matches only those two bases, unlike `rd_sep`, whose side condition
fails, and logs an error, on a read back from the same store. -/
theorem Apart32.rd {X Y : Addr} {lx ly : Nat} (h : Apart32 X Y lx ly) (m : Mem) (v : BitVec 256) (x o : Nat)
    (hx : x + 32 ≤ lx) (ho : o + 8 ≤ ly) :
    (m.writeW (X + BitVec.ofNat 64 x) v).readW (Y + BitVec.ofNat 64 o) 64 = m.readW (Y + BitVec.ofNat 64 o) 64 :=
  readW_writeW_disj m _ _ v 64 (h x o hx ho)

/-- Two regions, each below `2^64` and apart, give `Apart32`. -/
theorem apart32_of (X Y : Addr) (lx ly : Nat) (hx : X.toNat + lx ≤ 2 ^ 64) (hy : Y.toNat + ly ≤ 2 ^ 64)
    (h : X.toNat + lx ≤ Y.toNat ∨ Y.toNat + ly ≤ X.toNat) : Apart32 X Y lx ly := by
  intro x o h1 h2
  have e1 : (BitVec.ofNat 64 x).toNat = x := by rw [BitVec.toNat_ofNat]; omega
  have e2 : (BitVec.ofNat 64 o).toNat = o := by rw [BitVec.toNat_ofNat]; omega
  constructor <;> bv_omega

/-- A vector's four lanes, lowest first, as a store writes them. -/
abbrev v4 (a b c d : BitVec 64) : BitVec 256 := (d ++ c) ++ (b ++ a)

/-- `lea`'s sum of a base and an unscaled index. -/
theorem lea_index (x y : BitVec 64) : x + y * 1#64 + 0#64 = x + y := by
  rw [BitVec.mul_one, BitVec.add_zero]

theorem ofNat_add (p : Addr) (a b : Nat) : p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) :=
  off_off p a b

/-- A register's 32-bit move of a small literal. -/
theorem setWidth_lit (n : Nat) (h : n < 2 ^ 32) : (BitVec.ofNat 32 n).setWidth 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem psrlq29' (x : BitVec 128) : XShiftOp.eval .psrlq x 29 = (qword x 1 >>> 29) ++ (qword x 0 >>> 29) := rfl

theorem xor_app128 (a b c d : BitVec 64) :
    @HAppend.hAppend (BitVec 64) (BitVec 64) (BitVec 128) _ a b ^^^ @HAppend.hAppend (BitVec 64) (BitVec 64) (BitVec 128) _ c d =
      @HAppend.hAppend (BitVec 64) (BitVec 64) (BitVec 128) _ (a ^^^ c) (b ^^^ d) :=
  BitVec.xor_append

theorem xor_self64 (a : BitVec 64) : a ^^^ a = 0 := BitVec.xor_self

theorem ex_of_eq' {α : Type} {o : Option (α × List Leak)} {x : α} {t : List Leak} {P : α → Prop}
    (h : o = some (x, t)) (hp : P x) : ∃ s' t', o = some (s', t') ∧ P s' :=
  ⟨x, t, h, hp⟩

set_option hygiene false in
/-- `E.fits` of a term, by evaluation. -/
macro "sq_fits" : tactic => `(tactic| ((simp only [E.fits, E.ub]) <;> simp only [Nat.reduceAdd, Nat.reduceMul,
  Nat.reduceDiv, Nat.reduceLT, ite_true, ite_false, decide_true, decide_false, Bool.and_self, Bool.and_true,
  Bool.true_and]))

/-- A bound on `E.ub` of a term, by evaluation. -/
macro "sq_ub" : tactic => `(tactic| (simp only [E.ub]; (try simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv,
  Nat.reduceLT, ite_true, ite_false]); (try decide)))

end rind.x86_64.rsaz_sqr
