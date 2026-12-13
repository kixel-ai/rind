module
public import Rind.Armv7.Nist.Funs
public import Mathlib.Data.Nat.Digits.Defs
@[expose] public section
open Aeneas Aeneas.Std Result

/-! The 32-bit columns of rind's P-256 product and reductions. -/

namespace rind.armv7.nist

/-- The low `i` words of a running sum, in little-endian order. -/
def limbPrefix (x : List U32) (i : Nat) : Nat :=
  Nat.ofDigits (2 ^ 32) ((x.take i).map (·.val))

theorem limbPrefix_succ (x : List U32) (i : Nat) (h : i < x.length) :
    limbPrefix x (i + 1) = limbPrefix x i + (2 ^ 32) ^ i * x[i].val := by
  unfold limbPrefix
  rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some]
  rw [List.map_append, Nat.ofDigits_append, List.length_map, List.length_take, Nat.min_eq_left h.le]
  simp

private theorem halves (s : U64) :
    (do
      let hi ← s >>> 32#i32
      ok (UScalar.cast .U32 s, UScalar.cast .U32 hi)) ⦃ r =>
        r.1.val + 2 ^ 32 * r.2.val = s.val ⦄ := by
  step as ⟨hi, hhi, _⟩
  have hs : s.val < 2 ^ 64 := s.hBounds
  have h : hi.val = s.val / 2 ^ 32 := by rw [hhi]; simp [Nat.shiftRight_eq_div_pow]
  simp only [UScalar.cast_val_eq, UScalarTy.numBits, h]
  omega

/-- A row's multiply-accumulate fits exactly, even with two maximal addends. -/
@[step]
theorem mul_add_spec (a b c d : U32) :
    low.generic.limb32.p256_mul.mul_add a b c d ⦃ r =>
      r.1.val + 2 ^ 32 * r.2.val = a.val * b.val + c.val + d.val ⦄ := by
  unfold low.generic.limb32.p256_mul.mul_add
  simp only [lift, bind_ok]
  apply WP.spec_mono (halves _)
  intro r hr
  have ha : a.val < 2 ^ 32 := a.hBounds
  have hb : b.val < 2 ^ 32 := b.hBounds
  have hc : c.val < 2 ^ 32 := c.hBounds
  have hd : d.val < 2 ^ 32 := d.hBounds
  have hab : a.val * b.val ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  simp only [hr, core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq,
    core.convert.num.FromU64U32.from_val_eq, UScalar.size, UScalarTy.numBits]
  omega

/-- The high half of a three-limb sum is its carry. -/
@[step]
theorem add_spec (a b c : U32) :
    low.generic.limb32.p256_mul.add a b c ⦃ r =>
      r.1.val + 2 ^ 32 * r.2.val = a.val + b.val + c.val ⦄ := by
  unfold low.generic.limb32.p256_mul.add
  simp only [lift, bind_ok]
  apply WP.spec_mono (halves _)
  intro r hr
  have ha : a.val < 2 ^ 32 := a.hBounds
  have hb : b.val < 2 ^ 32 := b.hBounds
  have hc : c.val < 2 ^ 32 := c.hBounds
  simp only [hr, core.num.U64.wrapping_add_val_eq, core.convert.num.FromU64U32.from_val_eq,
    UScalar.size, UScalarTy.numBits]
  omega

/-- A shift by 31 extracts the most significant bit of a limb. -/
theorem top_bit (x : BitVec 32) : x >>> (31 : Nat) = if x.msb then 1#32 else 0#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.msb_eq_decide]
  have := x.isLt
  split <;> simp_all only [BitVec.toNat_ofNat, decide_eq_true_eq, not_le] <;> omega

private theorem borrow_bit (x y b : BitVec 32) (hb : b ≤ 1#32) :
    (((~~~x &&& y) ||| (~~~(x ^^^ y) &&& (x - y - b))) >>> (31 : Nat)) =
      if x < y ∨ (x = y ∧ b = 1#32) then 1#32 else 0#32 := by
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
theorem sub_borrow_spec (x y b : U32) (hb : b.val ≤ 1) :
    low.generic.limb32.mont.sub_borrow x y b ⦃ r =>
      r.2.val ≤ 1 ∧ x.val + 2 ^ 32 * r.2.val = r.1.val + y.val + b.val ⦄ := by
  simp only [low.generic.limb32.mont.sub_borrow, lift, bind_ok, low.ct.opaque,
    U32.Insts.RindLowCtOpaque.opaque, low.ct.opaque_u32]
  rw [show core.num.U32.BITS - 1#u32 = ok 31#u32 from rfl, bind_ok]
  step as ⟨hi, _, hhi⟩
  have hh : hi.bv = if x.bv < y.bv ∨ (x.bv = y.bv ∧ b.bv = 1#32) then 1#32 else 0#32 := by
    exact hhi.trans (borrow_bit x.bv y.bv b.bv hb)
  have hx : x.val < 2 ^ 32 := x.hBounds
  have hy : y.val < 2 ^ 32 := y.hBounds
  have hval : hi.val = if x.val < y.val ∨ (x.val = y.val ∧ b.val = 1) then 1 else 0 := by
    simp only [← UScalar.bv_toNat hi, hh, BitVec.lt_def, BitVec.toNat_eq, UScalar.bv_toNat x,
      UScalar.bv_toNat y, UScalar.bv_toNat b, BitVec.toNat_ofNat]
    split <;> rfl
  simp only [core.num.U32.wrapping_sub_val_eq, UScalar.size, UScalarTy.numBits, hval]
  split <;> omega

end rind.armv7.nist
