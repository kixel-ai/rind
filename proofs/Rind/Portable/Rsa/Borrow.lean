module
public import Rind.Portable.Rsa.Funs
@[expose] public section
open Aeneas Aeneas.Std Result rind.portable.rsa

namespace rind.portable

theorem u64_size : U64.size = 2 ^ 64 := by
  simp [U64.size, U64.numBits]

/-! ## Subtraction with borrow -/

/-- One limb of a subtraction with borrow, as two `overflowing_sub`s. -/
theorem sub_step (xi yi bw diff0 diff1 : Nat) (b1 b2 : Bool) (hxi : xi < 2 ^ 64) (hyi : yi < 2 ^ 64)
    (hbw : bw ≤ 1)
    (h1 : if xi < yi then diff0 + yi = xi + 2 ^ 64 ∧ b1 = true else diff0 = xi - yi ∧ b1 = false)
    (h2 : if diff0 < bw then diff1 + bw = diff0 + 2 ^ 64 ∧ b2 = true else diff1 = diff0 - bw ∧ b2 = false) :
    (xi : Int) - yi - bw = diff1 - 2 ^ 64 * (b1 || b2).toNat := by
  split_ifs at h1 h2 <;> obtain ⟨h1, rfl⟩ := h1 <;> obtain ⟨h2, rfl⟩ := h2 <;> simp <;> omega

theorem from_bool_val (b : Bool) : (core.convert.num.FromU64Bool.from b).val = b.toNat := by
  cases b <;> rfl

@[step]
theorem bignum_sub_borrow_spec (x y b : U64) (hb : b.val ≤ 1) :
    low.generic.bignum.sub_borrow x y b ⦃ r =>
      r.2.val ≤ 1 ∧ (x.val : Int) - y.val - b.val = r.1.val - 2 ^ 64 * r.2.val ⦄ := by
  unfold low.generic.bignum.sub_borrow
  step as ⟨diff, b1, hd1⟩
  step as ⟨diff1, b2, hd2⟩
  simp only [lift, bind_ok, WP.spec_ok]
  have hstep := sub_step x.val y.val b.val diff.val diff1.val b1 b2 x.hBounds y.hBounds hb
    (by simpa [u64_size] using hd1) (by simpa [u64_size] using hd2)
  rw [← from_bool_val] at hstep
  exact ⟨by rw [from_bool_val]; cases (b1 || b2) <;> simp, hstep⟩

end rind.portable
