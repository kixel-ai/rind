module
public import Rind.GcmSpec
public import Rind.VgAes
public import VerifiedGarbage.Spec.Gcm
@[expose] public section
open Polynomial

/-!
# pyca/verified-garbage's GHASH is Vale's

pyca/verified-garbage's (VG's) NIST SP 800-38D spec, `Spec/Gcm.lean`, which
`admin/import-vg-models` vendors, multiplies blocks bit by bit (Algorithm 1,
`VG.Spec.Gcm.mul`), Vale as polynomials. `toPoly_mul` proves the two products
equal and `toPoly_ghashFrom` GHASH over them, which `Rind.X86_64.GhashSsse3`
uses. The theorems are about VG's own definitions, so a re-pin that changes
them fails here.
-/

local notation "P" => Polynomial (ZMod 2)

set_option maxRecDepth 20000

namespace rind.vale.vg

/-! ## GHASH's product -/

/-- SP 800-38D's `V >> 1`, with `R` added back if the bit shifted out was 1:
one step of Algorithm 1, multiplication by `x`. -/
def step (v : BitVec 128) : BitVec 128 :=
  if v.getLsbD 0 then (v >>> 1) ^^^ VG.Spec.Gcm.R else v >>> 1

/-- A block's polynomial as SP 800-38D reads it: its leftmost bit is the
constant term. -/
noncomputable def msbPoly (v : BitVec 128) : P := reflect 127 (toPoly v)

theorem coeff_msbPoly (v : BitVec 128) (j : Nat) :
    (msbPoly v).coeff j = if j ≤ 127 ∧ v.getLsbD (127 - j) then 1 else 0 := by
  rw [msbPoly, coeff_reflect127]
  by_cases hj : j ≤ 127
  · rw [ite_eq_left hj, coeff_toPoly]; simp [hj]
  · rw [ite_eq_right hj, coeff_toPoly, BitVec.getLsbD_of_ge v j (by omega)]; simp [hj]

theorem small_msbPoly (v : BitVec 128) : Small (msbPoly v) := small_reflect (small_toPoly v)

theorem msbPoly_xor (a b : BitVec 128) : msbPoly (a ^^^ b) = msbPoly a + msbPoly b := by
  rw [msbPoly, toPoly_xor, reflect_add]; rfl

theorem getLsbD_R (k : Nat) : VG.Spec.Gcm.R.getLsbD k = (k = 120 ∨ k = 125 ∨ k = 126 ∨ k = 127 : Bool) := by
  by_cases hk : k < 128
  · interval_cases k <;> decide
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp; omega

/-- One step of Algorithm 1 multiplies by `x`, as `msbPoly` reads blocks. -/
theorem msbPoly_step (v : BitVec 128) :
    msbPoly (step v) + X * msbPoly v = C (if v.getLsbD 0 then 1 else 0) * gf128Modulus := by
  ext j
  rw [coeff_add, coeff_C_mul, coeff_modulus]
  have hs : ∀ k, (step v).getLsbD k =
      ((v >>> 1).getLsbD k ^^ (v.getLsbD 0 && VG.Spec.Gcm.R.getLsbD k)) := by
    intro k; unfold step; cases v.getLsbD 0 <;> simp
  rcases j with _ | j
  · simp only [coeff_msbPoly, hs, getLsbD_R, coeff_X_mul_zero]
    cases h0 : v.getLsbD 0 <;> simp
  · rw [coeff_X_mul, coeff_msbPoly, coeff_msbPoly, hs, getLsbD_R, BitVec.getLsbD_ushiftRight]
    by_cases hj : j ≤ 126
    · rw [show 1 + (127 - (j + 1)) = 127 - j by omega]
      have hS : (127 - (j + 1) = 120 ∨ 127 - (j + 1) = 125 ∨ 127 - (j + 1) = 126 ∨ 127 - (j + 1) = 127) ↔
          (j + 1 = 0 ∨ j + 1 = 1 ∨ j + 1 = 2 ∨ j + 1 = 7) := by omega
      simp only [hS, show j + 1 ≤ 127 by omega, show j ≤ 127 by omega, true_and,
        show j + 1 ≠ 128 by omega, ite_false, zero_add]
      cases v.getLsbD 0 <;> cases v.getLsbD (127 - j) <;>
        split_ifs <;> simp_all <;> decide
    · by_cases h127 : j = 127
      · subst h127; cases v.getLsbD 0 <;> simp
      · simp [show ¬ j + 1 ≤ 127 by omega, show ¬ j ≤ 127 by omega, show j + 1 ≠ 128 by omega]
        omega

/-- A polynomial of degree below 128 is its own remainder. -/
theorem mod_small {p : P} (hp : Small p) : p %ₘ gf128Modulus = p :=
  eq_of_dvd (small_mod p) hp ⟨-(p /ₘ gf128Modulus), by
    linear_combination modByMonic_add_div p gf128Modulus⟩

/-- Algorithm 1's step is the product by `x` reduced modulo the field's polynomial. -/
theorem msbPoly_step_mod (v : BitVec 128) : msbPoly (step v) = (X * msbPoly v) %ₘ gf128Modulus := by
  have h := msbPoly_step v
  have h2 : (2 : P) = 0 := two_eq_zero_P
  refine eq_of_dvd (small_msbPoly _) (small_mod _)
    ⟨C (if v.getLsbD 0 then 1 else 0) + (X * msbPoly v) /ₘ gf128Modulus, ?_⟩
  linear_combination h - modByMonic_add_div (X * msbPoly v) gf128Modulus - X * msbPoly v * h2

/-- The coefficients of `p` below `k`. -/
noncomputable def low (p : P) (k : Nat) : P := ∑ i ∈ Finset.range k, C (p.coeff i) * X ^ i

theorem low_succ (p : P) (k : Nat) : low p (k + 1) = low p k + C (p.coeff k) * X ^ k := by
  rw [low, Finset.sum_range_succ]; rfl

theorem low_small {p : P} (hp : Small p) : low p 128 = p := by
  ext j
  rw [low, coeff_sum_C_mul_X_pow]
  split
  · rfl
  · rw [hp.coeff (by omega)]

/-- One step of Algorithm 1's loop, on bit `i` of `x`. -/
def mulStep (x : BitVec 128) (zv : BitVec 128 × BitVec 128) (i : Nat) : BitVec 128 × BitVec 128 :=
  (if x.getMsbD i then zv.1 ^^^ zv.2 else zv.1, step zv.2)

theorem mul_eq (x y : BitVec 128) :
    VG.Spec.Gcm.mul x y = ((List.range 128).foldl (mulStep x) (0, y)).1 := by
  unfold VG.Spec.Gcm.mul
  congr 2

/-- Algorithm 1's state after `k` of its 128 steps: `Z` holds `x`'s bits
before `k` times `y`, and `V` holds `y` times `x^k`. -/
theorem mul_fold (x y : BitVec 128) : ∀ k, k ≤ 128 →
    msbPoly ((List.range k).foldl (mulStep x) (0, y)).1 =
        (low (msbPoly x) k * msbPoly y) %ₘ gf128Modulus ∧
      msbPoly ((List.range k).foldl (mulStep x) (0, y)).2 = (X ^ k * msbPoly y) %ₘ gf128Modulus
  | 0, _ => by
    simp only [List.range_zero, List.foldl_nil, low, Finset.range_zero, Finset.sum_empty, zero_mul,
      zero_modByMonic, pow_zero, one_mul, mod_small (small_msbPoly y), and_true]
    rw [msbPoly, toPoly_zero, reflect_zero]
  | k + 1, hk => by
    have ih := mul_fold x y k (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range k).foldl (mulStep x) (0, y) = zv at ih ⊢
    obtain ⟨z, v⟩ := zv
    obtain ⟨hz, hv⟩ := ih
    simp only [mulStep] at hz hv ⊢
    refine ⟨?_, ?_⟩
    · have hb : (msbPoly x).coeff k = if x.getMsbD k then 1 else 0 := by
        rw [coeff_msbPoly, BitVec.getMsbD_eq_getLsbD]
        by_cases hx : x.getLsbD (127 - k) <;>
          simp [hx, show k ≤ 127 by omega, show k < 128 by omega]
      rw [low_succ, hb, add_mul, add_modByMonic]
      split
      · rw [msbPoly_xor, hz, hv, map_one, one_mul]
      · rw [hz, map_zero, zero_mul, zero_mul, zero_modByMonic, add_zero]
    · rw [msbPoly_step_mod, hv, mul_comm, mod_mul_mod, pow_succ]
      congr 1; ring

/-- SP 800-38D's product, Algorithm 1, is Vale's `gf128_mul_rev` of the
blocks' polynomials. -/
theorem toPoly_mul (x y : BitVec 128) :
    toPoly (VG.Spec.Gcm.mul x y) = gf128MulRev (toPoly x) (toPoly y) := by
  have h := (mul_fold x y 128 le_rfl).1
  rw [low_small (small_msbPoly x), ← mul_eq] at h
  have hr : ∀ v : BitVec 128, reverse (toPoly v) 127 = msbPoly v :=
    fun v => reverse_eq_reflect (small_toPoly v)
  rw [gf128MulRev, hr, hr, gf128Mul, ← show msbPoly (VG.Spec.Gcm.mul x y) = _ from h,
    reverse_eq_reflect (small_msbPoly _), msbPoly, reflect_reflect]

/-- SP 800-38D's `GHASH`, continued from `y`, is Vale's on the blocks' polynomials. -/
theorem toPoly_ghashFrom (h : BitVec 128) : ∀ (xs : List (BitVec 128)) (y : BitVec 128),
    toPoly (VG.Spec.Gcm.ghashFrom h y xs) = ghashPoly (toPoly h) (toPoly y) (xs.map toPoly)
  | [], y => by rw [VG.Spec.Gcm.ghashFrom, List.foldl_nil, List.map_nil, ghashPoly_nil]
  | x :: xs, y => by
    rw [VG.Spec.Gcm.ghashFrom, List.foldl_cons, ← VG.Spec.Gcm.ghashFrom, toPoly_ghashFrom h xs,
      toPoly_mul, toPoly_xor, List.map_cons, ghashPoly_cons]

/-! ## Blocks and bytes -/

end rind.vale.vg
