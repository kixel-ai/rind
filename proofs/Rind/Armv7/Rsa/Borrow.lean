module
public import Rind.Armv7.Rsa.Funs
@[expose] public section
open Aeneas Aeneas.Std Result rind.armv7.rsa

namespace rind.armv7

theorem u64_size : U64.size = 2 ^ 64 := by
  simp [U64.size, U64.numBits]

/-- A shift by 63 extracts the most significant bit of a limb. -/
private theorem top_bit (x : BitVec 64) : x >>> (63 : Nat) = if x.msb then 1#64 else 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.msb_eq_decide]
  have := x.isLt
  split <;> simp_all only [BitVec.toNat_ofNat, decide_eq_true_eq, not_le] <;> omega

private theorem borrow_bit (x y b : BitVec 64) (hb : b ≤ 1#64) :
    (((~~~x &&& y) ||| (~~~(x ^^^ y) &&& (x - y - b))) >>> (63 : Nat)) =
      if x < y ∨ (x = y ∧ b = 1#64) then 1#64 else 0#64 := by
  rw [top_bit, BitVec.msb_or, BitVec.msb_and, BitVec.msb_and, BitVec.msb_not,
    BitVec.msb_not, BitVec.msb_xor]
  have xor_false (a b : Bool) : (a ^^ b) = false ↔ a = b := by cases a <;> cases b <;> decide
  have hx := x.isLt
  have hy := y.isLt
  simp only [BitVec.le_def, BitVec.lt_def, BitVec.toNat_eq, BitVec.msb_eq_decide,
    BitVec.toNat_sub, BitVec.toNat_ofNat, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', xor_false, decide_eq_decide, decide_eq_true_eq,
    decide_eq_false_iff_not] at hb ⊢
  split_ifs <;> first | rfl | omega

/-- The top-bit formula returns a bit and accounts for exactly one radix on borrow. -/
@[step]
theorem bignum_sub_borrow_spec (x y b : U64) (hb : b.val ≤ 1) :
    low.generic.bignum.sub_borrow x y b ⦃ r =>
      r.2.val ≤ 1 ∧ (x.val : Int) - y.val - b.val = r.1.val - 2 ^ 64 * r.2.val ⦄ := by
  simp only [low.generic.bignum.sub_borrow, lift, bind_ok, low.ct.opaque,
    U64.Insts.RindLowCtOpaque.opaque, low.ct.opaque_u64]
  step as ⟨hi, _, hhi⟩
  have hh : hi.bv = if x.bv < y.bv ∨ (x.bv = y.bv ∧ b.bv = 1#64) then 1#64 else 0#64 := by
    exact hhi.trans (borrow_bit x.bv y.bv b.bv hb)
  have hx : x.val < 2 ^ 64 := x.hBounds
  have hy : y.val < 2 ^ 64 := y.hBounds
  have hval : hi.val = if x.val < y.val ∨ (x.val = y.val ∧ b.val = 1) then 1 else 0 := by
    simp only [← UScalar.bv_toNat hi, hh, BitVec.lt_def, BitVec.toNat_eq, UScalar.bv_toNat x,
      UScalar.bv_toNat y, UScalar.bv_toNat b, BitVec.toNat_ofNat]
    split <;> rfl
  simp only [core.num.U64.wrapping_sub_val_eq, UScalar.size, UScalarTy.numBits, hval]
  split <;> omega

end rind.armv7
