module
public import Rind.Armv7.Aes.Funs
public import Rind.GcmSpec
@[expose] public section
open rind.armv7.aes
open Aeneas Aeneas.Std Result rind.vale rind.simd Polynomial

/-!
# armv7's integer GHASH

`low/generic/ghash_nohw.rs`, aws-lc's `gcm_nohw.c` in Rust, in its 32-bit
configuration. `gcm_mul32_nohw` multiplies carry-less by integer multiplies
of operands masked to every fourth bit, which `bv_decide` checks at every
input (`mul32_bv`); `gcm_mul64_split` takes the Karatsuba product of
32-bit halves. `GhashFold` uses the result.
-/

local notation "P" => Polynomial (ZMod 2)

namespace rind.armv7

open low.portable.ghash_nohw

/-! ## The 32-bit carry-less multiply -/

/-- The carry-less product of `a` and `b`'s low `k` bits. -/
def clmul32Aux (a b : BitVec 32) : Nat → BitVec 64
  | 0 => 0
  | k + 1 => clmul32Aux a b k ^^^ (if b.getLsbD k then a.setWidth 64 <<< k else 0)

/-- The carry-less product of two 32-bit words. -/
def clmul32 (a b : BitVec 32) : BitVec 64 := clmul32Aux a b 32

theorem toPoly_shift32 (a : BitVec 32) (k : ℕ) (hk : k < 32) :
    toPoly (a.setWidth 64 <<< k) = X ^ k * toPoly a := by
  ext j
  simp only [coeff_toPoly, coeff_X_pow_mul', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h1 : k ≤ j
  · simp only [h1, ite_true]
    by_cases h2 : j < 64
    · simp [h2, show ¬ j < k by omega, show j - k < 64 by omega]
    · rw [BitVec.getLsbD_of_ge a (j - k) (by omega)]; simp [h2]
  · simp [h1, show j < k by omega]

theorem toPoly_clmul32Aux (a b : BitVec 32) (k : ℕ) (hk : k ≤ 32) :
    toPoly (clmul32Aux a b k) = toPoly a * ∑ i ∈ Finset.range k, if b.getLsbD i then X ^ i else 0 := by
  induction k with
  | zero => simp [clmul32Aux, toPoly_zero']
  | succ k ih =>
    rw [clmul32Aux, toPoly_xor, ih (by omega), Finset.sum_range_succ, mul_add]
    by_cases hb : b.getLsbD k
    · simp only [hb, ite_true, toPoly_shift32 a k (by omega), mul_comm]
    · simp only [hb, Bool.false_eq_true, ite_false, toPoly_zero, mul_zero]

theorem toPoly_clmul32 (a b : BitVec 32) : toPoly (clmul32 a b) = toPoly a * toPoly b := by
  rw [clmul32, toPoly_clmul32Aux a b 32 le_rfl]
  rfl

/-- `gcm_mul32_nohw`'s masked integer products, on bits. -/
def mul32Masked (a b : BitVec 32) : BitVec 64 :=
  let m := fun x y : BitVec 32 => x.setWidth 64 * y.setWidth 64
  let a0 := a &&& 0x11111111#32
  let a1 := a &&& 0x22222222#32
  let a2 := a &&& 0x44444444#32
  let a3 := a &&& 0x88888888#32
  let b0 := b &&& 0x11111111#32
  let b1 := b &&& 0x22222222#32
  let b2 := b &&& 0x44444444#32
  let b3 := b &&& 0x88888888#32
  let c0 := m a0 b0 ^^^ m a1 b3 ^^^ m a2 b2 ^^^ m a3 b1
  let c1 := m a0 b1 ^^^ m a1 b0 ^^^ m a2 b3 ^^^ m a3 b2
  let c2 := m a0 b2 ^^^ m a1 b1 ^^^ m a2 b0 ^^^ m a3 b3
  let c3 := m a0 b3 ^^^ m a1 b2 ^^^ m a2 b1 ^^^ m a3 b0
  (c0 &&& 0x1111111111111111#64) ||| (c1 &&& 0x2222222222222222#64) |||
    (c2 &&& 0x4444444444444444#64) ||| (c3 &&& 0x8888888888888888#64)

set_option maxHeartbeats 1000000 in
/-- No carry of the masked products reaches a bit `gcm_mul32_nohw` keeps: one
term every four bits sums at most eight ones, below 16. -/
theorem mul32_bv (a b : BitVec 32) : mul32Masked a b = clmul32 a b := by
  simp only [mul32Masked, clmul32, clmul32Aux]
  bv_decide (config := { timeout := 600 })

theorem mul32_call_spec (x y : U32) :
    gcm_mul32_nohw.closure.Insts.CoreOpsFunctionFnPairU32U32U64.call () (x, y) ⦃ r =>
      r.bv = x.bv.setWidth 64 * y.bv.setWidth 64 ⦄ := by
  unfold gcm_mul32_nohw.closure.Insts.CoreOpsFunctionFnPairU32U32U64.call
  simp only [lift, bind_ok]
  have hx := x.hBounds
  have hy := y.hBounds
  have := Nat.mul_lt_mul'' hx hy
  step as ⟨r, hr⟩
  apply BitVec.eq_of_toNat_eq
  simp only [UScalar.bv_toNat, BitVec.toNat_mul, BitVec.toNat_setWidth, hr,
    core.convert.num.FromU64U32.from_val_eq]
  simp only [UScalarTy.numBits] at *
  rw [Nat.mod_eq_of_lt (by omega : x.val < 2 ^ 64), Nat.mod_eq_of_lt (by omega : y.val < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

/-- `gcm_mul32_nohw` is the carry-less product. -/
@[step]
theorem gcm_mul32_nohw_spec (a b : U32) :
    gcm_mul32_nohw a b ⦃ r => toPoly r.bv = toPoly a.bv * toPoly b.bv ⦄ := by
  unfold gcm_mul32_nohw
  simp only [lift, bind_ok]
  step with mul32_call_spec as ⟨p0, h0⟩
  step with mul32_call_spec as ⟨p1, h1⟩
  step with mul32_call_spec as ⟨p2, h2⟩
  step with mul32_call_spec as ⟨p3, h3⟩
  step with mul32_call_spec as ⟨p4, h4⟩
  step with mul32_call_spec as ⟨p5, h5⟩
  step with mul32_call_spec as ⟨p6, h6⟩
  step with mul32_call_spec as ⟨p7, h7⟩
  step with mul32_call_spec as ⟨p8, h8⟩
  step with mul32_call_spec as ⟨p9, h9⟩
  step with mul32_call_spec as ⟨p10, h10⟩
  step with mul32_call_spec as ⟨p11, h11⟩
  step with mul32_call_spec as ⟨p12, h12⟩
  step with mul32_call_spec as ⟨p13, h13⟩
  step with mul32_call_spec as ⟨p14, h14⟩
  step with mul32_call_spec as ⟨p15, h15⟩
  rw [← toPoly_clmul32, ← mul32_bv]
  congr 1
  simp only [UScalar.bv_or, UScalar.bv_and, UScalar.bv_xor, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, h15, mul32Masked]
  rfl

/-! ## The 64-bit and 128-bit Karatsuba products -/

theorem toPoly_split32 (x : BitVec 64) :
    toPoly x = toPoly (x.setWidth 32) + X ^ 32 * toPoly ((x >>> 32).setWidth 32) := by
  ext j
  simp only [coeff_add, coeff_toPoly, coeff_X_pow_mul', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases h : j < 32
  · simp [h, show ¬ 32 ≤ j by omega]
  · simp only [h, decide_false, Bool.false_and, show 32 ≤ j by omega, ite_true, Bool.false_eq_true,
      ite_false, zero_add]
    by_cases h2 : j - 32 < 32
    · simp [h2, show 32 + (j - 32) = j by omega]
    · rw [BitVec.getLsbD_of_ge x j (by omega)]; simp [h2]

theorem toPoly_shift_split (m : BitVec 64) :
    toPoly (m <<< 32) + X ^ 64 * toPoly (m >>> 32) = X ^ 32 * toPoly m := by
  ext j
  simp only [coeff_add, coeff_toPoly, coeff_X_pow_mul', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  by_cases h32 : j < 32
  · simp [h32, show ¬ 64 ≤ j by omega, show ¬ 32 ≤ j by omega]
  by_cases h64 : j < 64
  · simp only [h64, decide_true, h32, decide_false, Bool.not_false, Bool.true_and, show ¬ 64 ≤ j by omega,
      ite_false, add_zero, show 32 ≤ j by omega, ite_true]
  · simp only [h64, decide_false, Bool.false_and, Bool.false_eq_true, ite_false, zero_add,
      show 64 ≤ j by omega, ite_true, show 32 ≤ j by omega]
    by_cases h96 : j < 96
    · simp [show 32 + (j - 64) = j - 32 by omega, show j - 32 < 64 by omega]
    · rw [BitVec.getLsbD_of_ge m (32 + (j - 64)) (by omega), BitVec.getLsbD_of_ge m (j - 32) (by omega)]

/-- `gcm_mul64_split` is the carry-less product, its low word first. -/
@[step]
theorem gcm_mul64_split_spec (a b : U64) :
    gcm_mul64_split a b ⦃ r => toPoly r.1.bv + X ^ 64 * toPoly r.2.bv = toPoly a.bv * toPoly b.bv ⦄ := by
  unfold gcm_mul64_split
  step*
  have hc : ∀ x : U64, (UScalar.cast UScalarTy.U32 x).bv = x.bv.setWidth 32 := fun x => by
    rw [UScalar.cast_bv_eq]; rfl
  have hA := toPoly_split32 a.bv
  have hB := toPoly_split32 b.bv
  have hs := toPoly_shift_split mid.bv
  rw [← i_post1] at hA
  rw [← i1_post1] at hB
  rw [← hc, ← a0_post, ← hc, ← a1_post] at hA
  rw [← hc, ← b0_post, ← hc, ← b1_post] at hB
  simp only [i7_post1, i9_post1, i6_post1, i8_post1, toPoly_xor]
  rw [hA, hB]
  simp only [mid_post1, i5_post1, toPoly_xor, i4_post, i2_post1, i3_post1, lo_post, hi_post] at hs
  simp only [mid_post1, i5_post1, lo_post, hi_post]
  linear_combination hs + (X ^ 32 * (toPoly a0.bv * toPoly b0.bv + toPoly a1.bv * toPoly b1.bv)) * two_eq_zero_P

end rind.armv7
