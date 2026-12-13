module
public import Rind.Armv7.Nist.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

/-! The 32-bit columns of rind's P-256 product and reductions. -/

namespace rind.armv7.nist

private theorem halves (s : U64) :
    (do
      let hi ← s >>> 32#i32
      ok (UScalar.cast .U32 s, UScalar.cast .U32 hi)) ⦃ r =>
        r.1.val + 2 ^ 32 * r.2.val = s.val ⦄ := by
  step as ⟨hi, hhi, _⟩
  have hs : s.val < 2 ^ 64 := s.hBounds
  have h : hi.val = s.val / 2 ^ 32 := by rw [hhi]; simp [Nat.shiftRight_eq_div_pow]
  simp only [UScalar.cast_val_eq, UScalar.size, UScalarTy.numBits, h]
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

private theorem borrow_bit (x y b : BitVec 32) (hb : b ≤ 1#32) :
    (((~~~x &&& y) ||| (~~~(x ^^^ y) &&& (x - y - b))) >>> (31 : Nat)) =
      if x < y ∨ (x = y ∧ b = 1#32) then 1#32 else 0#32 := by
  bv_decide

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
    rw [hhi]
    simp only [UScalar.bv_or, UScalar.bv_and, UScalar.bv_not, UScalar.bv_xor,
      core.num.U32.wrapping_sub_bv_eq]
    exact borrow_bit x.bv y.bv b.bv hb
  have hx : x.val < 2 ^ 32 := x.hBounds
  have hy : y.val < 2 ^ 32 := y.hBounds
  have hval : hi.val = if x.val < y.val ∨ (x.val = y.val ∧ b.val = 1) then 1 else 0 := by
    rw [← UScalar.bv_toNat, hh]
    simp only [BitVec.lt_def, ← BitVec.toNat_eq, UScalar.bv_toNat, BitVec.toNat_ofNat]
    split <;> rfl
  simp only [core.num.U32.wrapping_sub_val_eq, UScalar.size, UScalarTy.numBits, hval]
  split <;> omega

end rind.armv7.nist
