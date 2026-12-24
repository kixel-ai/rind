module
public import Rind.X86_64.Asm
public import RindIsa.X86_64.MlDsa
public import Rind.S2nMlDsa
public import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

open VG VG.X86_64 Rind.X86_64.MlDsa
open rind.x86_64.asm rind.spec.s2n.mldsa

namespace rind.x86_64.point

/-! VPMULDQ consumes the even words of each 128-bit lane. Either shift
or duplicate puts the odd words there too. After reduction the blends
interleave the high halves of the two sets of signed products. -/

abbrev V := BitVec 128
def high (dup : Bool) (a : V) : V :=
  if dup then shufDwords a 0xf5 else XShiftOp.psrlq.eval a 32

def prod := Rind.X86_64.MulD.vpmuldq.eval
def wide (a b : V) (j : Nat) := qword (if j % 2 = 0 then a else b) (j / 2)
def reduceLane (inv q a : V) :=
  XBinOp.psubq.eval a (prod q (prod inv a))

def pack (dup rev : Bool) (a b : V) :=
  if rev then blendDwords b (high dup a) 5 else blendDwords (high dup a) b 10

theorem halves (x y : BitVec 64) :
    qword (x ++ y) 0 = y ∧ qword (x ++ y) 1 = x := by
  unfold qword
  bv_decide

theorem word_parts (a b c d : BitVec 32) :
    dword (ofDwords a b c d) 0 = a ∧ dword (ofDwords a b c d) 1 = b ∧
    dword (ofDwords a b c d) 2 = c ∧ dword (ofDwords a b c d) 3 = d := by
  unfold dword ofDwords
  bv_decide

/-- The high and low words selected within a 64-bit product. -/
theorem subword (x : V) (a b off : Nat) (h : b + 32 ≤ 64) (e : a+b = off) :
    (x.extractLsb' a 64).extractLsb' b 32 = x.extractLsb' off 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', decide_eq_true hj, Bool.true_and,
    decide_eq_true (show b+j < 64 by omega), ← Nat.add_assoc, e]

theorem high_even (dup : Bool) (x : V) :
    dword (high dup x) 0 = dword x 1 ∧ dword (high dup x) 2 = dword x 3 := by
  have shift : high false x = ((qword x 1 >>> 32) ++ (qword x 0 >>> 32)) := rfl
  have copy : high true x = ofDwords (dword x 1) (dword x 1) (dword x 3) (dword x 3) := rfl
  have upper (a : BitVec 64) : (a >>> 32).extractLsb' 0 32 = a.extractLsb' 32 32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp [hj]
  cases dup
  · rw [shift]
    unfold dword qword
    constructor
    · rw [BitVec.extractLsb'_append_eq_of_add_le (by decide), upper]
      apply subword <;> decide
    · rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
      change ((_ : BitVec 64) >>> 32).extractLsb' 0 32 = _
      rw [upper]
      apply subword <;> decide
  · simp [copy, word_parts]

theorem product_word (d e : Bool) (a b : V) (j : Nat) (hj : j < 4) :
    wide (prod a b) (prod (high d a) (high e b)) j =
      (dword a j).signExtend 64 * (dword b j).signExtend 64 := by
  interval_cases j <;> simp [wide, prod, Rind.X86_64.MulD.eval, halves, high_even]

theorem add_word (a b c d : V) (j : Nat) (hj : j < 4) :
    wide (XBinOp.paddq.eval a c) (XBinOp.paddq.eval b d) j = wide a b j + wide c d j := by
  interval_cases j <;> simp [wide, XBinOp.eval, halves]

theorem pack_word (dup rev : Bool) (a b : V) (j : Nat) (hj : j < 4) :
    dword (pack dup rev a b) j = (wide a b j).extractLsb' 32 32 := by
  have sel (x y : V) : blendDwords x y 10 =
      ofDwords (dword x 0) (dword y 1) (dword x 2) (dword y 3) := rfl
  have merge : pack dup rev a b = blendDwords (high dup a) b 10 := by cases rev <;> rfl
  rw [merge, sel]
  interval_cases j <;> simp [wide, word_parts, high_even] <;>
    unfold dword qword <;> symm <;> apply subword <;> decide

def Splat (x : V) (v : BitVec 32) := dword x 0 = v ∧ dword x 2 = v

theorem reduce_word (inv q a : V) (hi : Splat inv 58728449) (hq : Splat q 8380417)
    (j : Nat) (hj : j < 2) :
    (qword (reduceLane inv q a) j).extractLsb' 32 32 = accReduce (qword a j) := by
  have low (x : V) : dword x 0 = (qword x 0).extractLsb' 0 32 ∧
      dword x 2 = (qword x 1).extractLsb' 0 32 := by
    unfold dword qword
    constructor <;> symm <;> apply subword <;> decide
  have mul (x y : BitVec 32) :
      (x.signExtend 64 * y.signExtend 64).extractLsb' 0 32 = y * x := by
    rw [BitVec.mul_comm]
    change ((BitVec.ofInt 64 y.toInt * BitVec.ofInt 64 x.toInt)).extractLsb' 0 32 = _
    rw [← BitVec.ofInt_mul]
    have lo (z : Int) : (BitVec.ofInt 64 z).extractLsb' 0 32 = BitVec.ofInt 32 z := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, Nat.shiftRight_zero]
      omega
    rw [lo, BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
  interval_cases j <;>
    simp only [reduceLane, XBinOp.eval, prod, Rind.X86_64.MulD.eval, halves, hi.1, hi.2, hq.1,
      hq.2, low, mul, accReduce, show (8380417 : BitVec 32).signExtend 64 = 8380417 by decide] <;>
    rw [BitVec.mul_comm (8380417 : BitVec 64)]

theorem reduced (dup rev : Bool) (inv q a b : V) (hi : Splat inv 58728449) (hq : Splat q 8380417)
    (j : Nat) (hj : j < 4) :
    dword (pack dup rev (reduceLane inv q a) (reduceLane inv q b)) j = accReduce (wide a b j) := by
  rw [pack_word _ _ _ _ j hj]
  unfold wide
  split <;> apply reduce_word _ _ _ hi hq _ (by omega)

end rind.x86_64.point
