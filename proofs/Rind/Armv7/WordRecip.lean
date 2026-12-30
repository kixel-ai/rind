module
public import Rind.Armv7.RsaWords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa rind.armv7.rsa

/-!
# `word_recip` on armv7

`low::generic::bignum::word_recip` is s2n-bignum's reciprocal routine in Rust.
This bounds each approximation's error over the reals: a first guess within
about a quarter, a quartic series, two 64-bit Newton steps, and a full-size
one, each rounding down, then one correction.
-/

namespace rind.armv7

namespace WordRecip

/-- A quotient that rounds down, over the reals. -/
theorem floor_real (n k : Nat) (hk : 0 < k) :
    (k : ℝ) * (n / k : Nat) ≤ n ∧ (n : ℝ) < k * ((n / k : Nat) + 1) := by
  constructor
  · exact_mod_cast Nat.mul_div_le n k
  · exact_mod_cast Nat.lt_mul_div_succ n hk

/-- The first guess `x` of `2^64 / b`. -/
theorem first {b x : ℝ} (hb : 2 ^ 47 ≤ b) (hb' : b ≤ 2 ^ 48) (h1 : 2 ^ 32 * x ≤ 2 ^ 49 - b)
    (h2 : 2 ^ 49 - b < 2 ^ 32 * (x + 1)) : b * x ≤ 2 ^ 64 ∧ 2 ^ 64 - b * x ≤ 2 ^ 64 * 0.2501 := by
  have hb0 : 0 ≤ b := le_trans (by norm_num) hb
  have h3 := mul_le_mul_of_nonneg_left h1 hb0
  have h4 := mul_le_mul_of_nonneg_left h2.le hb0
  constructor
  · nlinarith [sq_nonneg (2 ^ 48 - b)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr (show b ≤ 2 ^ 48 + 2 ^ 47 by linarith))]

/-- The quartic series in the first guess's relative error `e`, from its top
bits `C` and `U`. -/
theorem series {e C U W : ℝ} (he : 0 ≤ e) (he' : e ≤ 0.2501) (hC : 0 ≤ C) (hU : 0 ≤ U)
    (hC1 : C ≤ e) (hC2 : e ≤ C + 1 / 2 ^ 15) (hU1 : U ≤ e) (hU2 : e ≤ U + 1 / 2 ^ 30)
    (hW1 : W ≤ (1 + C ^ 2) * (U + C ^ 2)) (hW2 : (1 + C ^ 2) * (U + C ^ 2) ≤ W + 1 / 2 ^ 30) :
    (1 - e) * (1 + W) ≤ 1 ∧ 1 - (1 - e) * (1 + W) ≤ 0.00115 := by
  have hT1 : C ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ hC hC1 2
  have hT2 : e ^ 2 ≤ C ^ 2 + 1 / 2 ^ 15 := by nlinarith
  have hT0 : 0 ≤ C ^ 2 := sq_nonneg C
  generalize C ^ 2 = T at *
  have hP1 : (1 + T) * (U + T) ≤ (1 + e ^ 2) * (e + e ^ 2) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
  have hP2 : (1 + e ^ 2) * (e + e ^ 2) ≤ (1 + T) * (U + T) + 3 / 2 ^ 15 := by
    have h1 : e + e ^ 2 ≤ U + T + 1 / 2 ^ 30 + 1 / 2 ^ 15 := by linarith
    have h2 : (1 + e ^ 2) * (e + e ^ 2) ≤ (1 + e ^ 2) * (U + T + 1 / 2 ^ 30 + 1 / 2 ^ 15) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : e ^ 2 * (U + T) ≤ (T + 1 / 2 ^ 15) * (U + T) :=
      mul_le_mul_of_nonneg_right hT2 (by linarith)
    have h4 : e ^ 2 ≤ 0.0626 := by nlinarith
    nlinarith
  have hid : (1 - e) * (1 + (1 + e ^ 2) * (e + e ^ 2)) = 1 - e ^ 5 := by ring
  have h1e : 0 ≤ 1 - e := by linarith
  have he5 : 0 ≤ e ^ 5 := by positivity
  have he5' : e ^ 5 ≤ 0.0009786 := (pow_le_pow_left₀ he he' 5).trans (by norm_num)
  constructor
  · have := mul_le_mul_of_nonneg_left (show 1 + W ≤ 1 + (1 + e ^ 2) * (e + e ^ 2) by linarith) h1e
    linarith
  · have h5 : 1 + (1 + e ^ 2) * (e + e ^ 2) ≤ 1 + W + 4 / 2 ^ 15 := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 h1e
    have h7 : (1 - e) * (4 / 2 ^ 15) ≤ 4 / 2 ^ 15 := by
      nlinarith
    nlinarith

/-- A Newton step on `b x ≤ P`, with quotient `i` of the residue by `k` and
`d` of `i x` by `P / (k m)`, where `m` scales `x` up. -/
theorem newton {b x i d P k m : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) (hP : 0 < P) (hk : 0 < k) (hm : 0 < m)
    (hD : b * x ≤ P) (hi : k * i ≤ P - b * x) (hi' : P - b * x < k * (i + 1))
    (hd : P / (k * m) * d ≤ i * x) (hd' : i * x < P / (k * m) * (d + 1)) :
    b * (m * x + d) ≤ m * P ∧
      m * P - b * (m * x + d) ≤ m * (P - b * x) ^ 2 / P + k * m + b := by
  have hc : 0 < P / (k * m) := by positivity
  have h1 : d ≤ i * x * (k * m) / P := by
    rw [le_div_iff₀ hP]
    calc d * P = P / (k * m) * d * (k * m) := by field_simp
      _ ≤ i * x * (k * m) := mul_le_mul_of_nonneg_right hd (by positivity)
  have h2 : i * x * (k * m) / P ≤ d + 1 := by
    rw [div_le_iff₀ hP]
    calc i * x * (k * m) ≤ P / (k * m) * (d + 1) * (k * m) := mul_le_mul_of_nonneg_right hd'.le (by positivity)
      _ = (d + 1) * P := by field_simp
  set D := P - b * x with hDd
  have hD0 : 0 ≤ D := by linarith
  have hbx : b * x = P - D := by rw [hDd]; ring
  have hbx0 : 0 ≤ b * x := mul_nonneg hb hx
  have h3 := mul_le_mul_of_nonneg_left h1 hb
  have h4 := mul_le_mul_of_nonneg_left h2 hb
  have e1 : b * (i * x * (k * m) / P) = m * (k * i) * (P - D) / P := by rw [← hbx]; ring
  rw [e1] at h3 h4
  have h5 : m * (k * i) * (P - D) / P ≤ m * D * (P - D) / P := by
    rw [← hbx]; gcongr
  have h6 : m * (D - k) * (P - D) / P ≤ m * (k * i) * (P - D) / P := by
    rw [← hbx]; gcongr; linarith
  have h7 : m * D * (P - D) / P = m * D - m * D ^ 2 / P := by field_simp
  have h8 : m * (D - k) * (P - D) / P = m * D - m * D ^ 2 / P - m * k * (1 - D / P) := by field_simp
  have h9 : 0 ≤ m * D ^ 2 / P := by positivity
  have h10 : m * k * (1 - D / P) ≤ k * m := by
    have : 0 ≤ D / P := by positivity
    nlinarith [mul_pos hm hk]
  constructor
  · calc b * (m * x + d) = m * (P - D) + b * d := by rw [← hbx]; ring
      _ ≤ m * P := by linarith
  · calc m * P - b * (m * x + d) = m * D - b * d := by rw [hDd]; ring
      _ ≤ _ := by linarith

/-- The last step, on `a x` just below `2^127`: `2 x + l` is `2^128 / a` to
within two units, from below. -/
theorem last {a x y k l : ℝ} (ha : 2 ^ 63 ≤ a) (hx : 0 < x) (hx' : x ≤ 2 ^ 64)
    (h1 : a * x < 2 ^ 127) (h2 : 2 ^ 127 - a * x ≤ 2 ^ 127 * (4 / 10 ^ 12))
    (hy : 2 ^ 60 * y ≤ a * x) (hy' : a * x < 2 ^ 60 * (y + 1)) (_hy0 : 0 ≤ 2 ^ 67 - y - 1)
    (hk : 2 ^ 33 * k ≤ x) (hk' : x < 2 ^ 33 * (k + 1)) (hk0 : 0 ≤ k)
    (hl : 2 ^ 33 * l ≤ (2 ^ 67 - y - 1) * k) (hl' : (2 ^ 67 - y - 1) * k < 2 ^ 33 * (l + 1)) :
    a * (2 * x + l) < 2 ^ 128 ∧ 2 ^ 128 < a * (2 * x + l + 2) := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  set F := 2 ^ 127 - a * x with hF
  have hF0 : 0 < F := by linarith
  have hax : a * x = 2 ^ 127 - F := by rw [hF]; ring
  set A := F / 2 ^ 60 with hA
  set B := x / 2 ^ 33 with hB
  have hFA : F = 2 ^ 60 * A := by rw [hA]; ring
  have hxB : x = 2 ^ 33 * B := by rw [hB]; ring
  have hA0 : 0 < A := by positivity
  have hB0 : 0 < B := by positivity
  have hl0 : 2 ^ 67 - y - 1 ≤ A := by linarith
  have hl1 : A - 1 ≤ 2 ^ 67 - y - 1 := by linarith
  have hkB : k ≤ B := by linarith
  have hkB' : B ≤ k + 1 := by linarith
  have haB : a * B = (2 ^ 127 - F) / 2 ^ 33 := by rw [← hax, hB]; ring
  have hu : (2 ^ 67 - y - 1) * k ≤ A * B := mul_le_mul hl0 hkB hk0 hA0.le
  have hd : A * B - A - B ≤ (2 ^ 67 - y - 1) * k := by nlinarith [mul_le_mul_of_nonneg_right hl1 hk0]
  constructor
  · have h3 : l ≤ A * B / 2 ^ 33 := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 ha0.le
    have h5 : a * (A * B / 2 ^ 33) = F * (2 ^ 127 - F) / 2 ^ 126 := by
      calc _ = A * (a * B) / 2 ^ 33 := by ring
        _ = _ := by rw [haB, hA]; ring
    rw [h5] at h4
    have h6 : 0 < F * F := mul_pos hF0 hF0
    calc a * (2 * x + l) = 2 * (2 ^ 127 - F) + a * l := by rw [← hax]; ring
      _ < 2 ^ 128 := by nlinarith
  · have h3 : (A * B - A - B) / 2 ^ 33 - 1 ≤ l := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 ha0.le
    have h5 : a * ((A * B - A - B) / 2 ^ 33 - 1) =
        F * (2 ^ 127 - F) / 2 ^ 126 - a * (A / 2 ^ 33 + B / 2 ^ 33 + 1) := by
      calc _ = A * (a * B) / 2 ^ 33 - a * (A / 2 ^ 33 + B / 2 ^ 33 + 1) := by ring
        _ = _ := by rw [haB, hA]; ring
    rw [h5] at h4
    have h6 : A / 2 ^ 33 + B / 2 ^ 33 + 1 ≤ 1.4 := by
      have : A ≤ 2 ^ 67 * (4 / 10 ^ 12) := by rw [hA, div_le_iff₀ (by norm_num)]; linarith
      have : B ≤ 2 ^ 31 := by rw [hB, div_le_iff₀ (by norm_num)]; linarith
      linarith
    have h7 := mul_le_mul_of_nonneg_left h6 ha0.le
    have h8 : F * F ≤ (2 ^ 127 * (4 / 10 ^ 12)) * (2 ^ 127 * (4 / 10 ^ 12)) := mul_le_mul h2 h2 hF0.le (by positivity)
    have h9 : a * (2 * x + l + 2) = 2 * (2 ^ 127 - F) + a * l + 2 * a := by rw [← hax]; ring
    rw [h9]
    nlinarith

/-! ## Over the integers -/

theorem first_nat (b : Nat) (hb : 2 ^ 47 ≤ b) (hb' : b ≤ 2 ^ 48) :
    b * ((2 ^ 49 - b) / 2 ^ 32) ≤ 2 ^ 64 ∧ (2 ^ 64 - b * ((2 ^ 49 - b) / 2 ^ 32)) * 10000 ≤ 2501 * 2 ^ 64 := by
  obtain ⟨h1, h2⟩ := floor_real (2 ^ 49 - b) (2 ^ 32) (by norm_num)
  generalize (2 ^ 49 - b) / 2 ^ 32 = x at *
  rw [Nat.cast_sub (by omega)] at h1 h2
  obtain ⟨h3, h4⟩ := first (b := (b : ℝ)) (x := (x : ℝ)) (by exact_mod_cast hb) (by exact_mod_cast hb')
    (by push_cast at h1; linarith) (by push_cast at h2; linarith)
  have h5 : b * x ≤ 2 ^ 64 := by exact_mod_cast h3
  refine ⟨h5, ?_⟩
  have h6 : ((2 ^ 64 - b * x : Nat) : ℝ) * 10000 ≤ 2501 * 2 ^ 64 := by
    rw [Nat.cast_sub h5]; push_cast; linarith
  exact_mod_cast h6

/-- The series, from `d = 2^64 - b x`'s top bits `c` and `u`. -/
theorem series_nat (b x d c u w y : Nat) (hb : b ≤ 2 ^ 48) (hd : b * x + d = 2 ^ 64)
    (hd' : d * 10000 ≤ 2501 * 2 ^ 64) (hc : c = d / 2 ^ 49) (hu : u = d / 2 ^ 34)
    (hw : w = (2 ^ 30 + c * c) * (u + c * c) / 2 ^ 30) (hy : y = (x * 2 ^ 30 + w * x) / 2 ^ 30) :
    b * y ≤ 2 ^ 64 ∧ (2 ^ 64 - b * y) * 100000 ≤ 117 * 2 ^ 64 := by
  obtain ⟨c1, c2⟩ := floor_real d (2 ^ 49) (by norm_num)
  obtain ⟨u1, u2⟩ := floor_real d (2 ^ 34) (by norm_num)
  obtain ⟨w1, w2⟩ := floor_real ((2 ^ 30 + c * c) * (u + c * c)) (2 ^ 30) (by norm_num)
  obtain ⟨y1, y2⟩ := floor_real (x * 2 ^ 30 + w * x) (2 ^ 30) (by norm_num)
  rw [← hc] at c1 c2
  rw [← hu] at u1 u2
  rw [← hw] at w1 w2
  rw [← hy] at y1 y2
  push_cast at c1 c2 u1 u2 w1 w2 y1 y2
  have hdR : (b : ℝ) * x + d = 2 ^ 64 := by exact_mod_cast hd
  have hdR' : (d : ℝ) * 10000 ≤ 2501 * 2 ^ 64 := by exact_mod_cast hd'
  have hbR : (b : ℝ) ≤ 2 ^ 48 := by exact_mod_cast hb
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hprod : (1 + ((c : ℝ) / 2 ^ 15) ^ 2) * ((u : ℝ) / 2 ^ 30 + ((c : ℝ) / 2 ^ 15) ^ 2) =
      ((2 ^ 30 + (c : ℝ) * c) * (u + c * c)) / 2 ^ 60 := by ring
  obtain ⟨s1, s2⟩ := series (e := (d : ℝ) / 2 ^ 64) (C := (c : ℝ) / 2 ^ 15) (U := (u : ℝ) / 2 ^ 30)
    (W := (w : ℝ) / 2 ^ 30) (by positivity) (by linarith) (by positivity) (by positivity) (by linarith)
    (by linarith) (by linarith) (by linarith) (by rw [hprod]; linarith) (by rw [hprod]; linarith)
  have hbx : (b : ℝ) * x = 2 ^ 64 * (1 - d / 2 ^ 64) := by linarith
  have key : (b : ℝ) * (x * (1 + w / 2 ^ 30)) = 2 ^ 64 * ((1 - d / 2 ^ 64) * (1 + w / 2 ^ 30)) := by
    rw [← mul_assoc, hbx]; ring
  have y1' := mul_le_mul_of_nonneg_left (show (y : ℝ) ≤ x * (1 + w / 2 ^ 30) by linarith) hb0
  have y2' := mul_le_mul_of_nonneg_left (show (x : ℝ) * (1 + w / 2 ^ 30) ≤ y + 1 by linarith) hb0
  rw [key] at y1' y2'
  have h5 : b * y ≤ 2 ^ 64 := by
    have : (b : ℝ) * y ≤ 2 ^ 64 := by linarith
    exact_mod_cast this
  refine ⟨h5, ?_⟩
  have h6 : ((2 ^ 64 - b * y : Nat) : ℝ) * 100000 ≤ 117 * 2 ^ 64 := by
    rw [Nat.cast_sub h5]; push_cast; linarith
  exact_mod_cast h6

/-- A Newton step over the integers, whose residue is `D`. -/
theorem newton_nat (b x D P k m q : Nat) (hP : P = q * (k * m)) (hq : 0 < q) (hk : 0 < k) (hm : 0 < m)
    (hD : b * x + D = P) :
    b * (m * x + D / k * x / q) ≤ m * P ∧
      ((m * P - b * (m * x + D / k * x / q) : Nat) : ℝ) ≤ m * (D : ℝ) ^ 2 / P + k * m + b := by
  obtain ⟨i1, i2⟩ := floor_real D k hk
  obtain ⟨d1, d2⟩ := floor_real (D / k * x) q hq
  generalize D / k * x / q = d at *
  generalize D / k = i at *
  have hDR : (P : ℝ) - b * x = D := by rw [← hD]; push_cast; ring
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hPR : (P : ℝ) = q * (k * m) := by rw [hP]; push_cast; ring
  have hP0 : (0 : ℝ) < P := by rw [hPR]; positivity
  have hPq : (P : ℝ) / (k * m) = q := by rw [hPR]; field_simp
  push_cast at d1 d2
  obtain ⟨n1, n2⟩ := newton (b := (b : ℝ)) (x := (x : ℝ)) (i := (i : ℝ)) (d := (d : ℝ)) (P := (P : ℝ))
    (k := (k : ℝ)) (m := (m : ℝ)) (Nat.cast_nonneg b) (Nat.cast_nonneg x) hP0 hkR hmR
    (by have : (0 : ℝ) ≤ D := Nat.cast_nonneg D
        linarith) (by rw [hDR]; exact i1) (by rw [hDR]; exact i2) (by rw [hPq]; exact d1) (by rw [hPq]; exact d2)
  have h : b * (m * x + d) ≤ m * P := by exact_mod_cast n1
  refine ⟨h, ?_⟩
  rw [Nat.cast_sub h, ← hDR]
  push_cast
  exact n2

/-- The first Newton step's residue. -/
theorem newton1 (b x D : Nat) (hb : b ≤ 2 ^ 48) (hD : b * x + D = 2 ^ 64) (hD' : D * 100000 ≤ 117 * 2 ^ 64) :
    b * (2 ^ 16 * x + D / 2 ^ 24 * x / 2 ^ 24) ≤ 2 ^ 80 ∧
      (2 ^ 80 - b * (2 ^ 16 * x + D / 2 ^ 24 * x / 2 ^ 24)) * 10 ^ 8 ≤ 137 * 2 ^ 80 := by
  obtain ⟨h1, h2⟩ := newton_nat b x D (2 ^ 64) (2 ^ 24) (2 ^ 16) (2 ^ 24) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hD
  generalize 2 ^ 16 * x + D / 2 ^ 24 * x / 2 ^ 24 = y at *
  rw [show 2 ^ 16 * 2 ^ 64 = 2 ^ 80 by norm_num] at h1 h2
  refine ⟨h1, ?_⟩
  have hDR : (D : ℝ) ≤ 117 * 2 ^ 64 / 100000 := by
    rw [le_div_iff₀ (by norm_num)]; exact_mod_cast hD'
  have hbR : (b : ℝ) ≤ 2 ^ 48 := by exact_mod_cast hb
  have hsq : (D : ℝ) ^ 2 ≤ (117 * 2 ^ 64 / 100000) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg D) hDR 2
  push_cast at h2
  have h3 : ((2 ^ 80 - b * y : Nat) : ℝ) * 10 ^ 8 ≤ 137 * 2 ^ 80 := by push_cast; linarith
  exact_mod_cast h3

/-- The second Newton step's residue. -/
theorem newton2 (b x D : Nat) (hb : b ≤ 2 ^ 48) (hD : b * x + D = 2 ^ 80) (hD' : D * 10 ^ 8 ≤ 137 * 2 ^ 80) :
    b * (2 ^ 31 * x + D / 2 ^ 32 * x / 2 ^ 17) ≤ 2 ^ 111 ∧
      (2 ^ 111 - b * (2 ^ 31 * x + D / 2 ^ 32 * x / 2 ^ 17)) * 10 ^ 13 ≤ 19 * 2 ^ 111 := by
  obtain ⟨h1, h2⟩ := newton_nat b x D (2 ^ 80) (2 ^ 32) (2 ^ 31) (2 ^ 17) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hD
  generalize 2 ^ 31 * x + D / 2 ^ 32 * x / 2 ^ 17 = y at *
  rw [show 2 ^ 31 * 2 ^ 80 = 2 ^ 111 by norm_num] at h1 h2
  refine ⟨h1, ?_⟩
  have hDR : (D : ℝ) ≤ 137 * 2 ^ 80 / 10 ^ 8 := by
    rw [le_div_iff₀ (by norm_num)]; exact_mod_cast hD'
  have hbR : (b : ℝ) ≤ 2 ^ 48 := by exact_mod_cast hb
  have hsq : (D : ℝ) ^ 2 ≤ (137 * 2 ^ 80 / 10 ^ 8) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg D) hDR 2
  push_cast at h2
  have h3 : ((2 ^ 111 - b * y : Nat) : ℝ) * 10 ^ 13 ≤ 19 * 2 ^ 111 := by push_cast; linarith
  exact_mod_cast h3

/-- What the last step leaves: `2 x + l` or one more is `⌈2^128 / a⌉ - 1`. -/
theorem last_nat (a x : Nat) (ha : 2 ^ 63 ≤ a) (hx : 0 < x) (hx' : x < 2 ^ 64) (h1 : a * x < 2 ^ 127)
    (h2 : (2 ^ 127 - a * x) * 10 ^ 12 ≤ 4 * 2 ^ 127) :
    a * (2 * x + (2 ^ 67 - 1 - a * x / 2 ^ 60) * (x / 2 ^ 33) / 2 ^ 33) < 2 ^ 128 ∧
      2 ^ 128 < a * (2 * x + (2 ^ 67 - 1 - a * x / 2 ^ 60) * (x / 2 ^ 33) / 2 ^ 33 + 2) := by
  have hy : a * x / 2 ^ 60 ≤ 2 ^ 67 - 1 := by omega
  obtain ⟨y1, y2⟩ := floor_real (a * x) (2 ^ 60) (by norm_num)
  obtain ⟨k1, k2⟩ := floor_real x (2 ^ 33) (by norm_num)
  obtain ⟨l1, l2⟩ := floor_real ((2 ^ 67 - 1 - a * x / 2 ^ 60) * (x / 2 ^ 33)) (2 ^ 33) (by norm_num)
  generalize (2 ^ 67 - 1 - a * x / 2 ^ 60) * (x / 2 ^ 33) / 2 ^ 33 = l at *
  have hyR : ((2 ^ 67 - 1 - a * x / 2 ^ 60 : Nat) : ℝ) = 2 ^ 67 - ((a * x / 2 ^ 60 : Nat) : ℝ) - 1 := by
    rw [Nat.cast_sub hy, Nat.cast_sub (by norm_num)]; push_cast; ring
  have hy0 : (0 : ℝ) ≤ 2 ^ 67 - ((a * x / 2 ^ 60 : Nat) : ℝ) - 1 := by rw [← hyR]; exact Nat.cast_nonneg _
  rw [Nat.cast_mul (2 ^ 67 - 1 - a * x / 2 ^ 60), hyR] at l1 l2
  generalize a * x / 2 ^ 60 = y at *
  generalize x / 2 ^ 33 = k at *
  have h2R : (2 ^ 127 - (a : ℝ) * x) * 10 ^ 12 ≤ 4 * 2 ^ 127 := by
    have h : ((2 ^ 127 - a * x : Nat) : ℝ) * 10 ^ 12 ≤ 4 * 2 ^ 127 := by exact_mod_cast h2
    rw [Nat.cast_sub h1.le] at h
    push_cast at h
    linarith
  push_cast at y1 y2 k1 k2 l1 l2
  obtain ⟨r1, r2⟩ := last (a := (a : ℝ)) (x := (x : ℝ)) (y := (y : ℝ)) (k := (k : ℝ)) (l := (l : ℝ))
    (by exact_mod_cast ha) (by exact_mod_cast hx) (by exact_mod_cast hx'.le) (by exact_mod_cast h1)
    (by linarith) (by linarith) (by linarith) hy0 (by linarith) (by linarith) (Nat.cast_nonneg k)
    (by linarith) (by linarith)
  constructor
  · exact_mod_cast r1
  · exact_mod_cast r2

/-! ## The translation -/

theorem lift_bind {α β : Type} (x : α) (f : α → Result β) (P : β → Prop)
    (h : ∀ y, y = x → f y ⦃ P ⦄) : (do let r ← lift x; f r) ⦃ P ⦄ := by
  simpa [lift] using h x rfl

theorem xor_ones (w n : Nat) (h : n < 2 ^ w) : (2 ^ w - 1) ^^^ n = 2 ^ w - 1 - n := by
  have := congrArg BitVec.toNat (BitVec.xor_allOnes (x := BitVec.ofNat w n))
  rw [BitVec.toNat_xor, BitVec.toNat_allOnes, BitVec.toNat_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
    Nat.xor_comm] at this
  exact this

theorem scalar64_size : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]
theorem word64_size : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
theorem scalar128_size : UScalar.size UScalarTy.U128 = 2 ^ 128 := by simp [U128.size, U128.numBits]

theorem mul_val (x y : U64) (h : x.val * y.val < 2 ^ 64) :
    (core.num.U64.wrapping_mul x y).val = x.val * y.val := by
  rw [core.num.U64.wrapping_mul_val_eq, scalar64_size, Nat.mod_eq_of_lt h]

theorem add_val (x y : U64) (h : x.val + y.val < 2 ^ 64) :
    (core.num.U64.wrapping_add x y).val = x.val + y.val := by
  rw [core.num.U64.wrapping_add_val_eq, scalar64_size, Nat.mod_eq_of_lt h]

theorem wide_mul_val (x y : U64) :
    (core.num.U128.wrapping_mul (core.convert.num.FromU128U64.from x) (core.convert.num.FromU128U64.from y)).val =
      x.val * y.val := by
  have hx : x.val < 2 ^ 64 := x.hBounds
  have hy : y.val < 2 ^ 64 := y.hBounds
  rw [core.num.U128.wrapping_mul_val_eq, scalar128_size, core.convert.num.FromU128U64.from_val_eq,
    core.convert.num.FromU128U64.from_val_eq]
  apply Nat.mod_eq_of_lt
  calc x.val * y.val < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hx hy
    _ = 2 ^ 128 := by norm_num

/-- The negated product is what `b x` falls short of `m 2^64` by. -/
theorem neg_mul_bind {β : Type} (b x : U64) (m D : Nat) (hD : b.val * x.val + D = m * 2 ^ 64) (hlt : D < 2 ^ 64)
    (f : U64 → Result β) (P : β → Prop) (h : ∀ d : U64, d.val = D → f d ⦃ P ⦄) :
    (do let p ← lift (core.num.U64.wrapping_mul b x)
        let d ← lift (core.num.U64.wrapping_sub 0#u64 p)
        f d) ⦃ P ⦄ := by
  simp only [lift, bind_ok, u64_zero_sub]
  apply h
  show (-(core.num.U64.wrapping_mul b x).bv : BitVec 64).toNat = D
  rw [BitVec.toNat_neg, show (core.num.U64.wrapping_mul b x).bv.toNat = b.val * x.val % 2 ^ 64 by
    rw [← scalar64_size]; exact core.num.U64.wrapping_mul_val_eq b x]
  omega

/-! The walk goes in stages, each over the lines up to its result. -/

variable {β : Type} (P : β → Prop)

theorem stage1 (a : U64) (ha : 2 ^ 63 ≤ a.val) (f : U64 → U64 → Result β)
    (h : ∀ b x1 : U64, b.val = a.val / 2 ^ 16 + 1 → b.val * x1.val ≤ 2 ^ 64 →
      (2 ^ 64 - b.val * x1.val) * 100000 ≤ 117 * 2 ^ 64 → f b x1 ⦃ P ⦄) :
    (do
      let i ← a >>> 16#i32
      let b ← lift (core.num.U64.wrapping_add i 1#u64)
      let i1 ← lift (562949953421311#u64 ^^^ i)
      let x ← i1 >>> 32#i32
      let i2 ← lift (core.num.U64.wrapping_mul b x)
      let d ← lift (core.num.U64.wrapping_sub 0#u64 i2)
      let i3 ← d >>> 49#i32
      let t ← lift (core.num.U64.wrapping_mul i3 i3)
      let i4 ← d >>> 34#i32
      let d1 ← lift (core.num.U64.wrapping_add i4 t)
      let i5 ← lift (t ||| 1073741824#u64)
      let i6 ← lift (core.num.U64.wrapping_mul i5 d1)
      let i7 ← i6 >>> 30#i32
      let t1 ← lift (core.num.U64.wrapping_mul i7 x)
      let i8 ← x <<< 30#i32
      let i9 ← lift (core.num.U64.wrapping_add i8 t1)
      let x1 ← i9 >>> 30#i32
      f b x1) ⦃ P ⦄ := by
  have ha64 : a.val < 2 ^ 64 := a.hBounds
  step as ⟨top, htop, _⟩
  have htop' : top.val = a.val / 2 ^ 16 := by rw [htop, Nat.shiftRight_eq_div_pow]
  refine lift_bind _ _ _ fun b hb => ?_
  have hbv : b.val = a.val / 2 ^ 16 + 1 := by rw [hb, add_val _ _ (by rw [htop']; simp; omega), htop']; rfl
  have hb1 : 2 ^ 47 ≤ b.val := by omega
  have hb2 : b.val ≤ 2 ^ 48 := by omega
  refine lift_bind _ _ _ fun i1 hi1 => ?_
  have hi1v : i1.val = 2 ^ 49 - b.val := by
    rw [hi1, UScalar.val_xor, show (562949953421311#u64).val = 2 ^ 49 - 1 by rfl, xor_ones 49 _ (by omega), htop', hbv]
    omega
  step as ⟨x0, hx0, _⟩
  have hx0v : x0.val = (2 ^ 49 - b.val) / 2 ^ 32 := by rw [hx0, Nat.shiftRight_eq_div_pow, hi1v]
  obtain ⟨f1, f2⟩ := first_nat b.val hb1 hb2
  rw [← hx0v] at f1 f2
  have hx0b : x0.val ≤ 2 ^ 17 := by rw [hx0v]; omega
  -- The series.
  refine neg_mul_bind b x0 1 (2 ^ 64 - b.val * x0.val) (by omega) (by omega) _ _ fun d hd => ?_
  have hdE : b.val * x0.val + d.val = 2 ^ 64 := by omega
  rw [← hd] at f2
  step as ⟨c, hc, _⟩
  have hcv : c.val = d.val / 2 ^ 49 := by rw [hc, Nat.shiftRight_eq_div_pow]
  have hc13 : c.val < 2 ^ 14 := by omega
  have hcc : c.val * c.val < 2 ^ 28 := by
    calc c.val * c.val < 2 ^ 14 * 2 ^ 14 := Nat.mul_lt_mul'' hc13 hc13
      _ = 2 ^ 28 := by norm_num
  refine lift_bind _ _ _ fun t ht => ?_
  have htv : t.val = c.val * c.val := by rw [ht, mul_val _ _ (by omega)]
  step as ⟨u, hu, _⟩
  have huv : u.val = d.val / 2 ^ 34 := by rw [hu, Nat.shiftRight_eq_div_pow]
  have hu29 : u.val < 2 ^ 29 := by omega
  refine lift_bind _ _ _ fun d1 hd1 => ?_
  have hd1v : d1.val = u.val + c.val * c.val := by rw [hd1, add_val _ _ (by omega), htv]
  refine lift_bind _ _ _ fun t' ht' => ?_
  have ht'v : t'.val = 2 ^ 30 + c.val * c.val := by
    rw [ht', UScalar.val_or, htv, show (1073741824#u64).val = 2 ^ 30 * 1 by rfl, Nat.or_comm,
      ← Nat.two_pow_add_eq_or_of_lt (by omega), mul_one]
  have hprod : t'.val * d1.val < 2 ^ 61 := by
    calc t'.val * d1.val < 2 ^ 31 * 2 ^ 30 := Nat.mul_lt_mul'' (by omega) (by omega)
      _ = 2 ^ 61 := by norm_num
  refine lift_bind _ _ _ fun p hp => ?_
  have hpv : p.val = t'.val * d1.val := by rw [hp, mul_val _ _ (by omega)]
  step as ⟨w, hw, _⟩
  have hwv : w.val = (2 ^ 30 + c.val * c.val) * (u.val + c.val * c.val) / 2 ^ 30 := by
    rw [hw, Nat.shiftRight_eq_div_pow, hpv, ht'v, hd1v]
  have hw31 : w.val < 2 ^ 31 := by
    rw [hwv, ← ht'v, ← hd1v]
    exact Nat.div_lt_of_lt_mul (by omega)
  have hwx : w.val * x0.val < 2 ^ 49 := by
    calc w.val * x0.val ≤ w.val * 2 ^ 17 := Nat.mul_le_mul_left _ hx0b
      _ < 2 ^ 49 := by omega
  refine lift_bind _ _ _ fun t1 ht1 => ?_
  have ht1v : t1.val = w.val * x0.val := by rw [ht1, mul_val _ _ (by omega)]
  step as ⟨i8, hi8, _⟩
  have hi8v : i8.val = x0.val * 2 ^ 30 := by
    rw [hi8, Nat.shiftLeft_eq, word64_size]
    exact Nat.mod_eq_of_lt (show x0.val * 2 ^ 30 < 2 ^ 64 by omega)
  refine lift_bind _ _ _ fun i9 hi9 => ?_
  have hi9v : i9.val = x0.val * 2 ^ 30 + w.val * x0.val := by rw [hi9, add_val _ _ (by omega), hi8v, ht1v]
  step as ⟨x1, hx1, _⟩
  have hx1v : x1.val = (x0.val * 2 ^ 30 + w.val * x0.val) / 2 ^ 30 := by
    rw [hx1, Nat.shiftRight_eq_div_pow, hi9v]
  obtain ⟨s1, s2⟩ := series_nat b.val x0.val d.val c.val u.val w.val x1.val hb2 hdE f2 hcv huv hwv hx1v
  exact h b x1 hbv s1 s2

theorem stage2 (b x1 : U64) (hb1 : 2 ^ 47 ≤ b.val) (hb2 : b.val ≤ 2 ^ 48) (s1 : b.val * x1.val ≤ 2 ^ 64)
    (s2 : (2 ^ 64 - b.val * x1.val) * 100000 ≤ 117 * 2 ^ 64) (f : U64 → Result β)
    (h : ∀ x2 : U64, b.val * x2.val ≤ 2 ^ 80 → (2 ^ 80 - b.val * x2.val) * 10 ^ 8 ≤ 137 * 2 ^ 80 → f x2 ⦃ P ⦄) :
    (do
      let i10 ← lift (core.num.U64.wrapping_mul b x1)
      let i11 ← lift (core.num.U64.wrapping_sub 0#u64 i10)
      let i12 ← i11 >>> 24#i32
      let i13 ← lift (core.num.U64.wrapping_mul i12 x1)
      let d2 ← i13 >>> 24#i32
      let i14 ← x1 <<< 16#i32
      let x2 ← lift (core.num.U64.wrapping_add i14 d2)
      f x2) ⦃ P ⦄ := by
  have hx1b : x1.val ≤ 2 ^ 17 := by
    by_contra h
    have := Nat.mul_le_mul hb1 (show 2 ^ 17 + 1 ≤ x1.val by omega)
    omega
  refine neg_mul_bind b x1 1 (2 ^ 64 - b.val * x1.val) (by omega) (by omega) _ _ fun D1 hD1 => ?_
  rw [← hD1] at s2
  step as ⟨i12, hi12, _⟩
  have hi12v : i12.val = D1.val / 2 ^ 24 := by rw [hi12, Nat.shiftRight_eq_div_pow]
  have hm1 : i12.val * x1.val < 2 ^ 58 := by
    calc i12.val * x1.val ≤ i12.val * 2 ^ 17 := Nat.mul_le_mul_left _ hx1b
      _ < 2 ^ 58 := by omega
  refine lift_bind _ _ _ fun i13 hi13 => ?_
  have hi13v : i13.val = i12.val * x1.val := by rw [hi13, mul_val _ _ (by omega)]
  step as ⟨d2, hd2, _⟩
  have hd2v : d2.val = D1.val / 2 ^ 24 * x1.val / 2 ^ 24 := by
    rw [hd2, Nat.shiftRight_eq_div_pow, hi13v, hi12v]
  step as ⟨i14, hi14, _⟩
  have hi14v : i14.val = x1.val * 2 ^ 16 := by
    rw [hi14, Nat.shiftLeft_eq, word64_size]
    exact Nat.mod_eq_of_lt (show x1.val * 2 ^ 16 < 2 ^ 64 by omega)
  refine lift_bind _ _ _ fun x2 hx2 => ?_
  have hd2b : d2.val < 2 ^ 34 := by rw [hd2v, ← hi12v]; exact Nat.div_lt_of_lt_mul (by omega)
  have hx2v : x2.val = 2 ^ 16 * x1.val + D1.val / 2 ^ 24 * x1.val / 2 ^ 24 := by
    rw [hx2, add_val _ _ (by omega), hi14v, ← hd2v]; ring
  obtain ⟨n1, n2⟩ := newton1 b.val x1.val D1.val hb2 (by omega) s2
  rw [← hx2v] at n1 n2
  exact h x2 n1 n2

theorem stage3 (b x2 : U64) (hb1 : 2 ^ 47 + 1 ≤ b.val) (hb2 : b.val ≤ 2 ^ 48) (n1 : b.val * x2.val ≤ 2 ^ 80)
    (n2 : (2 ^ 80 - b.val * x2.val) * 10 ^ 8 ≤ 137 * 2 ^ 80) (f : U64 → Result β)
    (h : ∀ x3 : U64, b.val * x3.val ≤ 2 ^ 111 → (2 ^ 111 - b.val * x3.val) * 10 ^ 13 ≤ 19 * 2 ^ 111 → f x3 ⦃ P ⦄) :
    (do
      let i15 ← lift (core.num.U64.wrapping_mul b x2)
      let i16 ← lift (core.num.U64.wrapping_sub 0#u64 i15)
      let i17 ← i16 >>> 32#i32
      let i18 ← lift (core.num.U64.wrapping_mul i17 x2)
      let d3 ← i18 >>> 17#i32
      let i19 ← x2 <<< 31#i32
      let x3 ← lift (core.num.U64.wrapping_add i19 d3)
      f x3) ⦃ P ⦄ := by
  have hx2b : x2.val ≤ 2 ^ 33 := by
    by_contra h
    have := Nat.mul_le_mul (show 2 ^ 47 ≤ b.val by omega) (show 2 ^ 33 + 1 ≤ x2.val by omega)
    omega
  refine neg_mul_bind b x2 (2 ^ 16) (2 ^ 80 - b.val * x2.val) (by omega) (by omega) _ _ fun D2 hD2 => ?_
  rw [← hD2] at n2
  step as ⟨i17, hi17, _⟩
  have hi17v : i17.val = D2.val / 2 ^ 32 := by rw [hi17, Nat.shiftRight_eq_div_pow]
  have hm2 : i17.val * x2.val < 2 ^ 63 := by
    calc i17.val * x2.val ≤ i17.val * 2 ^ 33 := Nat.mul_le_mul_left _ hx2b
      _ < 2 ^ 63 := by omega
  refine lift_bind _ _ _ fun i18 hi18 => ?_
  have hi18v : i18.val = i17.val * x2.val := by rw [hi18, mul_val _ _ (by omega)]
  step as ⟨d3, hd3, _⟩
  have hd3v : d3.val = D2.val / 2 ^ 32 * x2.val / 2 ^ 17 := by
    rw [hd3, Nat.shiftRight_eq_div_pow, hi18v, hi17v]
  obtain ⟨m1, m2⟩ := newton2 b.val x2.val D2.val hb2 (by omega) n2
  rw [← hd3v] at m1 m2
  have hx3b : 2 ^ 31 * x2.val + d3.val < 2 ^ 64 := by
    by_contra h
    have := Nat.mul_le_mul (show 2 ^ 47 + 1 ≤ b.val by omega) (Nat.not_lt.mp h)
    omega
  step as ⟨i19, hi19, _⟩
  have hi19v : i19.val = x2.val * 2 ^ 31 := by
    rw [hi19, Nat.shiftLeft_eq, word64_size]
    exact Nat.mod_eq_of_lt (show x2.val * 2 ^ 31 < 2 ^ 64 by omega)
  refine lift_bind _ _ _ fun x3 hx3 => ?_
  have hx3v : x3.val = 2 ^ 31 * x2.val + d3.val := by rw [hx3, add_val _ _ (by omega), hi19v]; ring
  rw [← hx3v] at m1 m2
  exact h x3 m1 m2

theorem scale (A B x : ℕ) (h : 2 ^ 16 * B ≤ A + 2 ^ 16 * x) (hx : x < 2 ^ 64)
    (m1 : B ≤ 2 ^ 111) (m2 : (2 ^ 111 - B) * 10 ^ 13 ≤ 19 * 2 ^ 111) :
    (2 ^ 127 - A) * 10 ^ 12 ≤ 4 * 2 ^ 127 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le m1
  rw [show 2 ^ 111 - B = d by omega] at m2
  have h' : 2 ^ 127 - A ≤ 2 ^ 16 * d + 2 ^ 80 := by omega
  calc (2 ^ 127 - A) * 10 ^ 12 ≤ (2 ^ 16 * d + 2 ^ 80) * 10 ^ 12 := Nat.mul_le_mul_right _ h'
    _ ≤ 4 * 2 ^ 127 := by norm_num at m2 ⊢; linarith

theorem stage4 (a b x3 : U64) (ha : 2 ^ 63 ≤ a.val) (hbv : b.val = a.val / 2 ^ 16 + 1)
    (m1 : b.val * x3.val ≤ 2 ^ 111) (m2 : (2 ^ 111 - b.val * x3.val) * 10 ^ 13 ≤ 19 * 2 ^ 111)
    (f : U64 → U64 → Result β)
    (h : ∀ i26 l' : U64, 2 ^ 64 + (i26.val + l'.val) % 2 ^ 64 < 2 ^ 65 →
      a.val * (2 ^ 64 + (i26.val + l'.val) % 2 ^ 64) < 2 ^ 128 →
      2 ^ 128 < a.val * (2 ^ 64 + (i26.val + l'.val) % 2 ^ 64 + 2) → f i26 l' ⦃ P ⦄) :
    (do
      let i20 ← lift (core.convert.num.FromU128U64.from a)
      let i21 ← lift (core.convert.num.FromU128U64.from x3)
      let product ← lift (core.num.U128.wrapping_mul i20 i21)
      let i22 ← product >>> 60#i32
      let i23 ← lift (UScalar.cast .U64 i22)
      let l ← lift (~~~ i23)
      let i24 ← x3 >>> 33#i32
      let i25 ← lift (core.num.U64.wrapping_mul l i24)
      let l1 ← i25 >>> 33#i32
      let i26 ← x3 <<< 1#i32
      f i26 l1) ⦃ P ⦄ := by
  have ha64 : a.val < 2 ^ 64 := a.hBounds
  -- `a x3` is just below `2^127`.
  have hab : a.val < 2 ^ 16 * b.val ∧ 2 ^ 16 * b.val ≤ a.val + 2 ^ 16 := by omega
  have hx3pos : 0 < x3.val := by
    rcases Nat.eq_zero_or_pos x3.val with h | h
    · rw [h, Nat.mul_zero, Nat.sub_zero, Nat.mul_comm] at m2
      have := Nat.le_of_mul_le_mul_right m2 (Nat.two_pow_pos 111)
      omega
    · exact h
  have hx3lt : x3.val < 2 ^ 64 := x3.hBounds
  have hP1 : a.val * x3.val < 2 ^ 127 := by
    have := Nat.mul_lt_mul_of_pos_right hab.1 hx3pos
    rw [mul_assoc] at this
    omega
  have hP2 : (2 ^ 127 - a.val * x3.val) * 10 ^ 12 ≤ 4 * 2 ^ 127 := by
    have := Nat.mul_le_mul_right x3.val hab.2
    rw [mul_assoc, add_mul] at this
    exact scale _ _ _ this hx3lt m1 m2
  obtain ⟨l1, l2⟩ := last_nat a.val x3.val ha hx3pos hx3lt hP1 hP2
  refine lift_bind _ _ _ fun wa hwa => ?_
  refine lift_bind _ _ _ fun wx hwx' => ?_
  refine lift_bind _ _ _ fun product hproduct => ?_
  have hprodv : product.val = a.val * x3.val := by rw [hproduct, hwa, hwx', wide_mul_val]
  step as ⟨i22, hi22, _⟩
  have hi22v : i22.val = a.val * x3.val / 2 ^ 60 := by rw [hi22, Nat.shiftRight_eq_div_pow, hprodv]
  refine lift_bind _ _ _ fun i23 hi23 => ?_
  have hi23v : i23.val = a.val * x3.val / 2 ^ 60 % 2 ^ 64 := by rw [hi23, UScalar.cast_val_eq, hi22v]; rfl
  refine lift_bind _ _ _ fun l hl => ?_
  have hlv : l.val = 2 ^ 67 - 1 - a.val * x3.val / 2 ^ 60 := by
    have : l.val = 2 ^ 64 - 1 - i23.val := by
      rw [hl]
      show (~~~i23.bv : BitVec 64).toNat = 2 ^ 64 - 1 - i23.bv.toNat
      exact BitVec.toNat_not
    omega
  have hl30 : l.val < 2 ^ 30 := by omega
  step as ⟨k, hk, _⟩
  have hkv : k.val = x3.val / 2 ^ 33 := by rw [hk, Nat.shiftRight_eq_div_pow]
  have hk31 : k.val < 2 ^ 31 := by omega
  have hlk : l.val * k.val < 2 ^ 61 := by
    calc l.val * k.val < 2 ^ 30 * 2 ^ 31 := Nat.mul_lt_mul'' hl30 hk31
      _ = 2 ^ 61 := by norm_num
  refine lift_bind _ _ _ fun i25 hi25 => ?_
  have hi25v : i25.val = l.val * k.val := by rw [hi25, mul_val _ _ (by omega)]
  step as ⟨l', hl', _⟩
  have hl'v : l'.val = (2 ^ 67 - 1 - a.val * x3.val / 2 ^ 60) * (x3.val / 2 ^ 33) / 2 ^ 33 := by
    rw [hl', Nat.shiftRight_eq_div_pow, hi25v, hlv, hkv]
  rw [← hl'v] at l1 l2
  have hS1 : 2 * x3.val + l'.val < 2 ^ 65 := by
    by_contra h
    have := Nat.mul_le_mul ha (Nat.not_lt.mp h)
    omega
  have hS2 : 2 ^ 64 ≤ 2 * x3.val + l'.val := by
    by_contra h
    have := Nat.mul_le_mul (show a.val ≤ 2 ^ 64 - 1 by omega)
      (show 2 * x3.val + l'.val + 2 ≤ 2 ^ 64 + 1 by omega)
    omega
  step as ⟨i26, hi26, _⟩
  have hi26v : i26.val = 2 * x3.val % 2 ^ 64 := by
    rw [hi26, word64_size, Nat.shiftLeft_eq, mul_comm x3.val]
  have hx4v : 2 ^ 64 + (i26.val + l'.val) % 2 ^ 64 = 2 * x3.val + l'.val := by
    have hl'b : l'.val < 2 ^ 64 := l'.hBounds
    omega
  exact h i26 l' (by omega) (by rw [hx4v]; exact l1) (by rw [hx4v]; exact l2)

end WordRecip

open WordRecip in
/-- `word_recip`: `r` with `2^64 + r` the greatest integer below `2^128 / a`,
for `a`'s top bit set. -/
theorem word_recip_spec (a : U64) (ha : 2 ^ 63 ≤ a.val) :
    low.generic.bignum.word_recip a ⦃ r =>
      (2 ^ 64 + r.val) * a.val < 2 ^ 128 ∧ 2 ^ 128 ≤ (2 ^ 64 + r.val + 1) * a.val ⦄ := by
  have ha64 : a.val < 2 ^ 64 := a.hBounds
  unfold low.generic.bignum.word_recip
  refine stage1 _ a ha _ fun b x1 hbv s1 s2 => ?_
  refine stage2 _ b x1 (by omega) (by omega) s1 s2 _ fun x2 n1 n2 => ?_
  refine stage3 _ b x2 (by omega) (by omega) n1 n2 _ fun x3 m1 m2 => ?_
  refine stage4 _ a b x3 ha hbv m1 m2 _ fun i26 l' _ l1 l2 => ?_
  refine lift_bind _ _ _ fun x4 hx4 => ?_
  have hx4v : x4.val = (i26.val + l'.val) % 2 ^ 64 := by
    rw [hx4, core.num.U64.wrapping_add_val_eq, scalar64_size]
  rw [← hx4v] at l1 l2
  have hx4lt : x4.val < 2 ^ 64 := x4.hBounds
  refine lift_bind _ _ _ fun plus hplus => ?_
  have hplusv : plus.val = (x4.val + 1) % 2 ^ 64 := by
    rw [hplus, core.num.U64.wrapping_add_val_eq, scalar64_size]; rfl
  step with is_zero_spec plus as ⟨z, hz⟩
  refine lift_bind _ _ _ fun p1 hp1 => ?_
  have hp1v : p1.val = if x4.val = 2 ^ 64 - 1 then x4.val else x4.val + 1 := by
    rw [hp1, core.num.U64.wrapping_sub_val_eq, scalar64_size, hz, hplusv]
    split <;> split <;> omega
  refine lift_bind _ _ _ fun wa' hwa' => ?_
  refine lift_bind _ _ _ fun wp hwp => ?_
  refine lift_bind _ _ _ fun pr hpr => ?_
  have hprv : pr.val = a.val * p1.val := by rw [hpr, hwa', hwp, wide_mul_val]
  step as ⟨i31, hi31, _⟩
  have hp1lt : p1.val < 2 ^ 64 := p1.hBounds
  have hi31v : i31.val = a.val * p1.val / 2 ^ 64 := by rw [hi31, Nat.shiftRight_eq_div_pow, hprv]
  have hi31lt : a.val * p1.val / 2 ^ 64 < 2 ^ 64 := by
    apply Nat.div_lt_of_lt_mul
    exact Nat.mul_lt_mul'' ha64 hp1lt
  refine lift_bind _ _ _ fun high hhigh => ?_
  have hhighv : high.val = a.val * p1.val / 2 ^ 64 := by
    rw [hhigh, UScalar.cast_val_eq, hi31v]; exact Nat.mod_eq_of_lt hi31lt
  simp only [lift, bind_ok]
  step as ⟨cy, _, hcy'⟩
  have hcy := word_carry_val high a cy hcy'
  simp only [low.ct.opaque, U64.Insts.RindLowCtOpaque.opaque, low.ct.opaque_u64, bind_ok, WP.spec_ok]
  have hiff : 2 ^ 64 ≤ high.val + a.val ↔ 2 ^ 128 ≤ a.val * (2 ^ 64 + p1.val) := by
    rw [hhighv, mul_add]; omega
  rw [core.num.U64.wrapping_sub_val_eq, scalar64_size, hcy]
  have e1 : a.val * (2 ^ 64 + x4.val + 1) = a.val * (2 ^ 64 + x4.val) + a.val := by ring
  have e2 : a.val * (2 ^ 64 + x4.val + 2) = a.val * (2 ^ 64 + x4.val) + 2 * a.val := by ring
  rw [e2] at l2
  by_cases hw' : x4.val = 2 ^ 64 - 1
  · rw [ite_eq_left hw'] at hp1v
    have hno : ¬ 2 ^ 64 ≤ high.val + a.val := by rw [hiff, hp1v]; omega
    rw [ite_eq_right hno, hp1v]
    have : (2 ^ 64 - 0 + x4.val) % 2 ^ 64 = x4.val := by omega
    refine ⟨?_, ?_⟩
    · rw [show (x4.val + (2 ^ 64 - 0)) % 2 ^ 64 = x4.val by omega, mul_comm]; exact l1
    · rw [show (x4.val + (2 ^ 64 - 0)) % 2 ^ 64 = x4.val by omega, mul_comm, e1]
      have := Nat.mul_le_mul_right (2 ^ 64 + x4.val + 1) ha
      omega
  · rw [ite_eq_right hw'] at hp1v
    by_cases hc' : 2 ^ 64 ≤ high.val + a.val
    · rw [ite_eq_left hc', hp1v]
      rw [hiff, hp1v, show a.val * (2 ^ 64 + (x4.val + 1)) = a.val * (2 ^ 64 + x4.val) + a.val by ring] at hc'
      rw [show (x4.val + 1 + (2 ^ 64 - 1)) % 2 ^ 64 = x4.val by omega]
      exact ⟨by rw [mul_comm]; exact l1, by rw [mul_comm, e1]; exact hc'⟩
    · rw [ite_eq_right hc', hp1v]
      rw [hiff, hp1v, show a.val * (2 ^ 64 + (x4.val + 1)) = a.val * (2 ^ 64 + x4.val) + a.val by ring] at hc'
      rw [show (x4.val + 1 + (2 ^ 64 - 0)) % 2 ^ 64 = x4.val + 1 by omega]
      refine ⟨by rw [mul_comm, ← add_assoc, e1]; omega, ?_⟩
      rw [mul_comm, show a.val * (2 ^ 64 + (x4.val + 1) + 1) = a.val * (2 ^ 64 + x4.val) + 2 * a.val by ring]
      omega

end rind.armv7
