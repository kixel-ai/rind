module

public import VerifiedGarbage.Proof.Weierstrass.Booth
public import VerifiedGarbage.Proof.Weierstrass.PrimeOrder
public import VerifiedGarbage.Proof.Weierstrass.JacCoZ
public import VerifiedGarbage.Proof.Weierstrass.JacMadd
import VerifiedGarbage.Proof.Weierstrass.WinJacMath
import VerifiedGarbage.Proof.Framework.Omega

/-!
# Odd 5-bit windows: why no addition is exceptional, on any target

The regular recoding of an odd scalar `k` into `J` odd digits
`d_j = 2 e_j - 31 ∈ [-31, 31]`, `k = Σ_{j<J} d_j 32^j`: `e_j` is window `j`
of `q = (k + 32^J - 1) / 2` (`oq`, `oe`), which the code reads as the 5-bit
windows of `k + 32^J - 1` from its bit 1. With no zero digit, the window
method adds every digit's point, `[|d_j|]P` from a table of odd multiples
reflected for `d_j < 0` (`oddPt`), and needs no mask for a zero digit or an
accumulator `O`.

The accumulator before digit `j` is `[32 S_{j+1}]P`, `S_j = Σ_{i ≥ j} d_i 32^(i-j)`
(`oS`; `S_j = 32 S_{j+1} + d_j`, `oS_step`, and `S_0 = k`, `oS_zero`). Every
`S_j` with `j < J` is odd, so at least 1, and `32^j S_j < k + 32^j`
(`oS_mul`), so the accumulator is never `O` and its sum with the digit's
point is not either (`S_j < n`). The operands are equal only if
`n ∣ 32 S_{j+1} - d_j`, which lies in `(0, n)` for `j ≥ 1`; for `j = 0` it is
`k - 2 d_0 < n + 62`, `n` itself only if `n mod 64 ≥ 33` (`loop_noexc`),
which P-256's `n mod 64 = 17` is not. The top digit is 1 for
`k ≤ 2 · 32^(J-1)` (`oe_top`), so the accumulator starts as `P`.

The table's sums `[2m - 1]P + [2]P` for `1 ≤ m ≤ 16` are not exceptional for
`n > 33` (`tbl_noexc`). An even `k` is replaced by `n - k` (`oddK`), which
for a point killed by `n` (`KilledByN`) gives the opposite point
(`mul_oddK`), of the same `x`.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.OddWin

open Spec.Weierstrass

variable {C : Curve}

/-! ## The recoding -/

/-- The recoded scalar, `(k + 32^J - 1) / 2`, whose 5-bit windows are the digits' `e_j`. -/
def oq (J k : Nat) : Nat := (k + (32 ^ J - 1)) / 2

/-- Window `j` of the recoded scalar: the digit `2 e_j - 31`. -/
def oe (J k j : Nat) : Nat := oq J k / 32 ^ j % 32

/-- The digits from `j` up, `Σ_{i ≥ j} d_i 32^(i-j)`. -/
def oS (J k j : Nat) : Nat := 2 * (oq J k / 32 ^ j) + 1 - 32 ^ (J - j)

/-- The point of digit `j`: `[2 e_j - 31]P`, as `[31 - 2 e_j]P` reflected for `e_j < 16`. -/
def oddPt (C : Curve) (P : Point C) (J k j : Nat) : Point C :=
  if 16 ≤ oe J k j then mul (2 * oe J k j - 31) P else negPt (mul (31 - 2 * oe J k j) P)

theorem oe_lt (J k j : Nat) : oe J k j < 32 := Nat.mod_lt _ (by decide)

/-- `2 q = k + 32^J - 1` for odd `k`. -/
theorem two_oq {J k : Nat} (hk : k % 2 = 1) (hJ : 1 ≤ J) : 2 * oq J k = k + 32 ^ J - 1 := by
  have hp : 0 < 32 ^ J := Nat.pow_pos (by decide)
  have he : (k + (32 ^ J - 1)) % 2 = 0 := by
    obtain ⟨J, rfl⟩ : ∃ i, J = i + 1 := ⟨J - 1, by omega_arith⟩
    have : 32 ^ (J + 1) % 2 = 0 := by rw [Nat.pow_succ, Nat.mul_mod]; simp
    omega_arith
  unfold oq; omega_arith

/-- The power `32^(J - j)`'s multiple: `32^J = 32^j 32^(J - j)`. -/
theorem pow_split {J j : Nat} (hj : j ≤ J) : 32 ^ J = 32 ^ j * 32 ^ (J - j) := by
  rw [← Nat.pow_add, Nat.add_sub_cancel' hj]

/-- The subtraction in `oS` is exact. -/
theorem oS_valid {J k j : Nat} (hk : k % 2 = 1) (hJ : 1 ≤ J) (hj : j ≤ J) :
    32 ^ (J - j) ≤ 2 * (oq J k / 32 ^ j) + 1 := by
  have h2 := two_oq (J := J) hk hJ
  have hp : 0 < 32 ^ j := Nat.pow_pos (by decide)
  have hd := Nat.div_add_mod (oq J k) (32 ^ j)
  have hr := Nat.mod_lt (oq J k) hp
  have hs := pow_split hj
  generalize oq J k / 32 ^ j = Q at hd ⊢
  generalize oq J k % 32 ^ j = r at hd hr
  generalize oq J k = q at h2 hd
  rw [hs] at h2
  generalize 32 ^ (J - j) = M at h2 ⊢
  generalize 32 ^ j = a at hp hd hr h2
  refine Nat.le_of_not_lt fun h => ?_
  have hle : a * (2 * Q + 2) ≤ a * M := Nat.mul_le_mul_left a (by omega_arith)
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc] at hle
  omega_arith

/-- `32^j S_j + 2 (q mod 32^j) + 1 = k + 32^j`. -/
theorem oS_mul {J k j : Nat} (hk : k % 2 = 1) (hJ : 1 ≤ J) (hj : j ≤ J) :
    32 ^ j * oS J k j + 2 * (oq J k % 32 ^ j) + 1 = k + 32 ^ j := by
  have hv := oS_valid (J := J) (j := j) hk hJ hj
  have h2 := two_oq (J := J) hk hJ
  have hd := Nat.div_add_mod (oq J k) (32 ^ j)
  have hs := pow_split hj
  have hp : 0 < 32 ^ j := Nat.pow_pos (by decide)
  unfold oS
  generalize oq J k / 32 ^ j = Q at hd hv ⊢
  generalize oq J k % 32 ^ j = r at hd ⊢
  generalize oq J k = q at h2 hd
  rw [hs] at h2
  generalize 32 ^ (J - j) = M at h2 hv ⊢
  generalize 32 ^ j = a at hp hd h2 ⊢
  have e : a * (2 * Q + 1 - M) + a * M = a * (2 * Q) + a := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hv, Nat.mul_add, Nat.mul_one]
  rw [Nat.mul_left_comm a 2 Q] at e
  omega_arith

/-- `S_0 = k`. -/
theorem oS_zero {J k : Nat} (hk : k % 2 = 1) (hJ : 1 ≤ J) : oS J k 0 = k := by
  have := oS_mul (J := J) (j := 0) hk hJ (Nat.zero_le _)
  simp only [Nat.pow_zero, Nat.mod_one, Nat.one_mul] at this
  omega_arith

/-- `S_j = 32 S_{j+1} + d_j`, with `d_j = 2 e_j - 31`. -/
theorem oS_step {J k j : Nat} (hk : k % 2 = 1) (hj : j < J) :
    oS J k j + 31 = 32 * oS J k (j + 1) + 2 * oe J k j := by
  have hv := oS_valid (J := J) (j := j) hk (by omega_arith) (Nat.le_of_lt hj)
  have hv' := oS_valid (J := J) (j := j + 1) hk (by omega_arith) hj
  have hq : oq J k / 32 ^ j = 32 * (oq J k / 32 ^ (j + 1)) + oe J k j := by
    rw [oe, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    have := Nat.div_add_mod (oq J k / 32 ^ j) 32
    omega_arith
  have hM : 32 ^ (J - j) = 32 * 32 ^ (J - (j + 1)) := by
    rw [show J - j = J - (j + 1) + 1 by omega_arith, Nat.pow_succ, Nat.mul_comm]
  unfold oS
  rw [hq, hM] at hv ⊢
  omega_arith

theorem oS_odd {J k j : Nat} (hk : k % 2 = 1) (hj : j < J) : oS J k j % 2 = 1 := by
  have := oS_step hk hj
  omega_arith

theorem oS_pos {J k j : Nat} (hk : k % 2 = 1) (hj : j < J) : 1 ≤ oS J k j := by
  have := oS_odd hk hj
  omega_arith

/-- `S_j ≤ k / 32^j + 1`. -/
theorem oS_le {J k j : Nat} (hk : k % 2 = 1) (hJ : 1 ≤ J) (hj : j ≤ J) :
    oS J k j ≤ k / 32 ^ j + 1 := by
  have h := oS_mul hk hJ hj
  have hp : 0 < 32 ^ j := Nat.pow_pos (by decide)
  have h1 : oS J k j * 32 ^ j ≤ k + 32 ^ j := by rw [Nat.mul_comm]; omega_arith
  have h2 : oS J k j ≤ (k + 32 ^ j) / 32 ^ j := (Nat.le_div_iff_mul_le hp).mpr h1
  rwa [Nat.add_div_right _ hp] at h2

/-- For `j ≥ 1`, `S_j ≤ k / 32 + 1`. -/
theorem oS_le_32 {J k j : Nat} (hk : k % 2 = 1) (hj : j ≤ J) (h1 : 1 ≤ j) : oS J k j ≤ k / 32 + 1 := by
  have := oS_le hk (by omega_arith) hj
  have : k / 32 ^ j ≤ k / 32 := Nat.div_le_div_left (by
    calc 32 = 32 ^ 1 := rfl
      _ ≤ 32 ^ j := Nat.pow_le_pow_right (by decide) h1) (by decide)
  omega_arith

/-- The top window is 16, its digit 1, for `k ≤ 2 · 32^(J-1)`. -/
theorem oe_top {J k : Nat} (hk : k % 2 = 1) (hJ : 1 ≤ J) (hkb : k ≤ 2 * 32 ^ (J - 1)) :
    oe J k (J - 1) = 16 ∧ oS J k (J - 1) = 1 := by
  have h2 := two_oq (J := J) hk hJ
  have hs : 32 ^ J = 32 * 32 ^ (J - 1) := by
    rw [show J = J - 1 + 1 by omega_arith, Nat.pow_succ, Nat.add_sub_cancel, Nat.mul_comm]
  have hp : 0 < 32 ^ (J - 1) := Nat.pow_pos (by decide)
  have hQ : oq J k / 32 ^ (J - 1) = 16 := by
    rw [Nat.div_eq_iff hp]
    constructor <;> rw [hs] at h2 <;> omega_arith
  refine ⟨by rw [oe, hQ], ?_⟩
  unfold oS
  rw [hQ, show J - (J - 1) = 1 by omega_arith]

/-! ## Points -/

/-- The digit's point as an integer multiple. -/
theorem oddPt_zmul (P : Point C) (J k j : Nat) :
    oddPt C P J k j = zmul (2 * (oe J k j : Int) - 31) P := by
  unfold oddPt zmul
  by_cases h : 16 ≤ oe J k j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true (by omega_arith))]
    congr 1; omega_arith
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false (by omega_arith))]
    congr 2; omega_arith

theorem onCurve_oddPt (hC : Law C) {P : Point C} (hP : onCurve C P = true) (J k j : Nat) :
    onCurve C (oddPt C P J k j) = true := by
  unfold oddPt
  split
  · exact hC.onCurve_mul hP _
  · exact onCurve_negPt (hC.onCurve_mul hP _)

/-- An iteration's addition: `[32 S_{j+1}]P + [d_j]P = [S_j]P`. -/
theorem win_add (hC : Law C) {P : Point C} (hP : onCurve C P = true) {J k j : Nat}
    (hk : k % 2 = 1) (hj : j < J) :
    Spec.Weierstrass.add (mul (32 * oS J k (j + 1)) P) (oddPt C P J k j) = mul (oS J k j) P := by
  have hs := oS_step hk hj
  have hpos := oS_pos hk hj
  unfold oddPt
  split
  · rw [hC.add_mul_mul hP]; congr 1; omega_arith
  · rw [hC.add_mul_neg hP (by omega_arith)]; congr 1; omega_arith

/-! ## No exceptional addition -/

/-- A positive multiple of `n` below `2 n` is `n`. -/
theorem eq_of_dvd_lt {n : Nat} {x : Int} (h : (n : Int) ∣ x) (h0 : 0 < x) (h2 : x < 2 * n) : x = n := by
  obtain ⟨c, rfl⟩ := h
  rcases Int.lt_or_le c 1 with h1 | h1
  · have : (n : Int) * c ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega_arith) (by omega_arith)
    omega_arith
  · rcases Int.lt_or_le c 2 with h3 | h3
    · have : c = 1 := by omega_arith
      subst this; omega_arith
    · have : (n : Int) * 2 ≤ n * c := Int.mul_le_mul_of_nonneg_left h3 (by omega_arith)
      omega_arith

/-- The loop's addition of digit `j`'s point to `[32 S_{j+1}]P`, `j + 1 < J`:
the accumulator is not `O`, and the points differ and are not opposite. -/
theorem loop_noexc (hC : Law C) (hO : PrimeOrder C) {P : Point C} (hP : onCurve C P = true)
    (hP0 : P ≠ .infinity) (hn2 : C.n % 2 = 1) (hn64 : C.n % 64 < 33) (hnb : 128 ≤ C.n)
    {J k j : Nat} (hk : k % 2 = 1) (hkn : k < C.n) (hj : j + 1 < J) :
    mul (32 * oS J k (j + 1)) P ≠ .infinity ∧ mul (32 * oS J k (j + 1)) P ≠ oddPt C P J k j ∧
      Spec.Weierstrass.add (mul (32 * oS J k (j + 1)) P) (oddPt C P J k j) ≠ .infinity := by
  have hs := oS_step (J := J) (j := j) hk (by omega_arith)
  have h1 := oS_pos (J := J) (j := j + 1) hk hj
  have h0 := oS_pos (J := J) (j := j) hk (by omega_arith)
  have he := oe_lt J k j
  -- `S_j < n`, and `S_j ≤ k / 32 + 1` for `j ≥ 1`.
  have hS : oS J k j < C.n ∧ (1 ≤ j → oS J k j ≤ k / 32 + 1) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [oS_zero (J := J) hk (by omega_arith)]; exact ⟨hkn, fun h => absurd h (by decide)⟩
    · have := oS_le_32 (J := J) hk (j := j) (by omega_arith) hj1
      exact ⟨by omega_arith, fun _ => this⟩
  have hadd := win_add hC hP (J := J) (j := j) hk (by omega_arith)
  generalize oS J k (j + 1) = s1 at hs h1 hadd ⊢
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hd := hO P hP hP0 _ h
    have := eq_of_dvd_lt (n := C.n) (x := ((32 * s1 : Nat) : Int)) (Int.natCast_dvd_natCast.mpr hd)
      (by omega_arith) (by omega_arith)
    omega_arith
  · rw [oddPt_zmul, ← zmul_natCast] at h
    have hd := Window5.zmul_dvd hC hO hP hP0 h
    have := eq_of_dvd_lt hd (by omega_arith) (by omega_arith)
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · -- `k - 2 d_0 = n` makes `n mod 64 = 63 - 2 e_0 ≥ 33`.
      rw [oS_zero (J := J) hk (by omega_arith)] at hs
      have h2 := two_oq (J := J) hk (by omega_arith)
      have hq := Nat.div_add_mod (oq J k) 32
      have hp : 32 ^ J = 64 * (32 ^ (J - 2) * 16) := by
        rw [show J = J - 2 + 2 by omega_arith, Nat.pow_add, Nat.add_sub_cancel]; omega_arith
      have : oe J k 0 = oq J k % 32 := by simp [oe]
      omega_arith
    · have := hS.2 hj1
      omega_arith
  · rw [hadd] at h
    exact Window5.mul_ne_infinity hO hP hP0 h0 hS.1 h

/-- The table's co-Z addition `[2m - 1]P + [2]P`, `1 ≤ m ≤ 16`, for `n > 33`: the
points differ and are not opposite. -/
theorem tbl_noexc (hC : Law C) (hO : PrimeOrder C) {P : Point C} (hP : onCurve C P = true)
    (hP0 : P ≠ .infinity) (hn : 34 ≤ C.n) {m : Nat} (h1 : 1 ≤ m) (h16 : m ≤ 16) :
    mul (2 * m - 1) P ≠ mul 2 P ∧
      Spec.Weierstrass.add (mul (2 * m - 1) P) (mul 2 P) ≠ .infinity := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' : zmul ((2 : Nat) : Int) P = zmul ((2 * m - 1 : Nat) : Int) P := by
      rw [zmul_natCast, zmul_natCast, h]
    have hd := Window5.zmul_dvd hC hO hP hP0 h'
    have hd' : (C.n : Int) ∣ ((2 * m - 1 : Nat) : Int) - (2 : Nat) := by
      rw [← Int.neg_sub]; exact Int.dvd_neg.mpr hd
    rcases Nat.lt_or_ge m 2 with hm | hm
    · have : m = 1 := by omega_arith
      subst this
      exact Window5.not_dvd_of_pos_lt (n := C.n) (x := (2 : Nat) - ((2 * 1 - 1 : Nat) : Int))
        (by omega_arith) (by omega_arith) hd
    · exact Window5.not_dvd_of_pos_lt (n := C.n) (x := ((2 * m - 1 : Nat) : Int) - (2 : Nat))
        (by omega_arith) (by omega_arith) hd'
  · rw [hC.add_mul_mul hP] at h
    exact Window5.mul_ne_infinity hO hP hP0 (m := 2 * m - 1 + 2) (by omega_arith) (by omega_arith) h

/-! ## Odd scalars -/

/-- The odd scalar for `d`: `d` if odd, else `n - d`. -/
def oddK (n d : Nat) : Nat := if d % 2 = 1 then d else n - d

theorem oddK_odd {n d : Nat} (hn : n % 2 = 1) (hd : d ≤ n) : oddK n d % 2 = 1 := by
  unfold oddK; split <;> omega_arith

theorem oddK_lt {n d : Nat} (hd1 : 1 ≤ d) (hdn : d < n) : 1 ≤ oddK n d ∧ oddK n d < n := by
  unfold oddK; split <;> omega_arith

/-- `[n - d]P = -[d]P` for a point killed by `n`, so `oddK` gives `±[d]P`. -/
theorem mul_oddK (hC : Law C) {P : Point C} (hP : onCurve C P = true) (hK : mul C.n P = .infinity)
    {d : Nat} (hd1 : 1 ≤ d) (hd : d ≤ C.n) :
    mul (oddK C.n d) P = if d % 2 = 1 then mul d P else negPt (mul d P) := by
  unfold oddK
  split
  · rfl
  · have e := hC.add_zmul hP (C.n : Int) (-(d : Int))
    rw [zmul_natCast, hK, infinity_add', show (C.n : Int) + -(d : Int) = ((C.n - d : Nat) : Int) by omega_arith,
      zmul_natCast] at e
    rw [← e, zmul, ite_eq_right_of_eq_false _ _ (eq_false (by omega_arith))]
    congr 2; omega_arith

/-! ## Reading the digits -/

/-- The table's entry for a digit: the multiple `2 ix + 1` is the digit's, up to its sign. -/
def ix (e : Nat) : Nat := if 16 ≤ e then e - 16 else 15 - e

/-- The entry is the digit's point, with its `y` negated for a negative digit. -/
theorem ent_pt {P : Point C} {J k j : Nat} {x y y' : Fe C} (hy : y' = if 16 ≤ oe J k j then y else -y) (h : InvJ C x y 1 (mul (2 * ix (oe J k j) + 1) P)) :
    InvJ C x y' 1 (oddPt C P J k j) := by
  have hlt := oe_lt J k j
  unfold oddPt
  unfold ix at h
  generalize oe J k j = v at *
  by_cases hv : 16 ≤ v
  · have t := eq_true hv
    rw [ite_eq_left_of_eq_true _ _ t] at h hy ⊢
    rw [hy, show 2 * v - 31 = 2 * (v - 16) + 1 by omega_arith]; exact h
  · have t := eq_false hv
    rw [ite_eq_right_of_eq_false _ _ t] at h hy ⊢
    rw [hy, show 31 - 2 * v = 2 * (15 - v) + 1 by omega_arith]; exact h.negY

/-- The recoded scalar's windows but the top one are in the scalar's bits from the first. -/
theorem oe_bits {J k j : Nat} (hk : k % 2 = 1) (hj : j + 1 < J) : oe J k j = k / 2 / 32 ^ j % 32 := by
  have e : oq J k = k / 2 + 32 ^ (J - 1 - j - 1) * 16 * 32 * 32 ^ j := by
    have h2 := two_oq (J := J) hk (by omega_arith)
    have : 32 ^ J = 32 * (32 ^ (J - 1 - j - 1) * 32 * 32 ^ j) := by
      rw [← Nat.pow_succ, ← Nat.pow_add, Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega_arith
    rw [Nat.mul_assoc (32 ^ _) 16 32, show 16 * 32 = 32 * 16 from rfl, ← Nat.mul_assoc (32 ^ _) 32 16, Nat.mul_assoc _ 16, Nat.mul_comm 16, ← Nat.mul_assoc]
    omega_arith
  rw [oe, e, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.add_mul_mod_self_right]

end VG.Proof.Weierstrass.OddWin

namespace VG.Proof.Weierstrass

open Spec.Weierstrass

variable {C : Curve}

/-- ZADDU is not exceptional: for `1 ≤ m ≤ 16`, triples of `2 P` and
`[2m - 1]P` sharing `Z ≠ 0` have different `X`. -/
theorem zadduO_x (hC : Law C) (hO : PrimeOrder C) {P : Point C} (hP : onCurve C P = true)
    (hP0 : P ≠ .infinity) (hn : 34 ≤ C.n) {m : Nat} (h1 : 1 ≤ m) (h16 : m ≤ 16) {X1 Y1 X2 Y2 Z : Fe C}
    (hd : InvJ C X1 Y1 Z (mul 2 P)) (hm : InvJ C X2 Y2 Z (mul (2 * m - 1) P)) (hz : Z ≠ 0) :
    X1 - X2 ≠ 0 := by
  intro hx
  obtain ⟨ne1, ne2⟩ := OddWin.tbl_noexc hC hO hP hP0 hn h1 h16
  obtain hx' : X1 * (Z * Z) - X2 * (Z * Z) = 0 := by
    obtain e : X1 * (Z * Z) - X2 * (Z * Z) = (X1 - X2) * (Z * Z) := by grind
    rw [e, hx]; grind
  by_cases hy : Y1 * Z * (Z * Z) - Y2 * Z * (Z * Z) = 0
  · exact ne1 (hm.same hC hd hz hz hx' hy)
  · exact ne2 (hm.opposite hC (hC.onCurve_mul hP _) (hC.onCurve_mul hP 2) hd hz hz hx' hy)

/-- A point, by the inverse of its `Z`. -/
theorem aff_pt (hC : Law C) {X Y Z w : Fe C} {Q : Point C} (h : InvJ C X Y Z Q) (hw : w * Z = 1) : InvJ C (X * (w * w)) (w * Y * (w * w)) 1 Q :=
  h.rescale hC (l := w) (m := 1) (fun h0 => hC.one_ne_zero (by rw [← hw, h0]; grind)) hC.one_ne_zero (by grind) (by grind) (by rw [← hw]; grind)

/-- An addition of a point in affine coordinates, neither exceptional. -/
theorem InvJ.maddE (hC : Law C) (ha : AM3 C) {A W : Point C} (hA : onCurve C A = true) (hW : onCurve C W = true)
    (n0 : A ≠ .infinity) (n1 : A ≠ W) {X Y Z x y : Fe C} (jA : InvJ C X Y Z A) (hE : InvJ C x y 1 W) :
    InvJ C (maddJF X Y Z x y).1 (maddJF X Y Z x y).2.1 (maddJF X Y Z x y).2.2 (Spec.Weierstrass.add A W) := by
  cases W with
  | infinity => exact absurd ((hE.z_zero_iff hC).mpr rfl) hC.one_ne_zero
  | affine x2 y2 =>
  obtain ⟨ex2, ey2⟩ := hE.affine_coords hC
  obtain rfl : x = x2 := by rw [ex2]; grind
  obtain rfl : y = y2 := by rw [ey2]; grind
  exact jA.madd hC ha hA hW (fun h => n0 ((jA.z_zero_iff hC).mp h)) n1

end VG.Proof.Weierstrass

/-!
## Odd 4-bit windows

As `OddWin`, which is about 5-bit windows: `k` is `J` odd digits
`2 e_j - 15`, and no addition is exceptional.
-/

namespace VG.Proof.Weierstrass.Odd4

open Spec.Weierstrass VG.Proof.Weierstrass

variable {C : Curve}

/-! ## The recoding -/

/-- The recoded scalar, `(k + 16^J - 1) / 2`, whose 4-bit windows are the digits' `e_j`. -/
def oq (J k : Nat) : Nat := (k + (16 ^ J - 1)) / 2

/-- Window `j` of the recoded scalar: the digit `2 e_j - 15`. -/
def oe (J k j : Nat) : Nat := oq J k / 16 ^ j % 16

/-- The digits from `j` up, `Σ_{i ≥ j} d_i 16^(i-j)`. -/
def oS (J k j : Nat) : Nat := 2 * (oq J k / 16 ^ j) + 1 - 16 ^ (J - j)

/-- The point of digit `j`: `[2 e_j - 15]P`, as `[15 - 2 e_j]P` reflected for `e_j < 8`. -/
def oddPt (C : Curve) (P : Point C) (J k j : Nat) : Point C :=
  if 8 ≤ oe J k j then mul (2 * oe J k j - 15) P else negPt (mul (15 - 2 * oe J k j) P)

theorem oe_lt (J k j : Nat) : oe J k j < 16 := Nat.mod_lt _ (by decide)

/-- `2 q = k + 16^J - 1` for odd `k`. -/
theorem two_oq {J k : Nat} (hk : k % 2 = 1) (hJ : 1 ≤ J) : 2 * oq J k = k + 16 ^ J - 1 := by
  have hp : 0 < 16 ^ J := Nat.pow_pos (by decide)
  have he : (k + (16 ^ J - 1)) % 2 = 0 := by
    obtain ⟨J, rfl⟩ : ∃ i, J = i + 1 := ⟨J - 1, by omega⟩
    have : 16 ^ (J + 1) % 2 = 0 := by rw [Nat.pow_succ, Nat.mul_mod]; simp
    omega
  unfold oq; omega

/-- The power `16^(J - j)`'s multiple: `16^J = 16^j 16^(J - j)`. -/
theorem pow_split {J j : Nat} (hj : j ≤ J) : 16 ^ J = 16 ^ j * 16 ^ (J - j) := by
  rw [← Nat.pow_add, Nat.add_sub_cancel' hj]

/-- The subtraction in `oS` is exact. -/
theorem oS_valid {J k j : Nat} (hk : k % 2 = 1) (hJ : 1 ≤ J) (hj : j ≤ J) :
    16 ^ (J - j) ≤ 2 * (oq J k / 16 ^ j) + 1 := by
  have h2 := two_oq (J := J) hk hJ
  have hp : 0 < 16 ^ j := Nat.pow_pos (by decide)
  have hd := Nat.div_add_mod (oq J k) (16 ^ j)
  have hr := Nat.mod_lt (oq J k) hp
  have hs := pow_split hj
  generalize oq J k / 16 ^ j = Q at hd ⊢
  generalize oq J k % 16 ^ j = r at hd hr
  generalize oq J k = q at h2 hd
  rw [hs] at h2
  generalize 16 ^ (J - j) = M at h2 ⊢
  generalize 16 ^ j = a at hp hd hr h2
  refine Nat.le_of_not_lt fun h => ?_
  have hle : a * (2 * Q + 2) ≤ a * M := Nat.mul_le_mul_left a (by omega)
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc] at hle
  omega

/-- `16^j S_j + 2 (q mod 16^j) + 1 = k + 16^j`. -/
theorem oS_mul {J k j : Nat} (hk : k % 2 = 1) (hJ : 1 ≤ J) (hj : j ≤ J) :
    16 ^ j * oS J k j + 2 * (oq J k % 16 ^ j) + 1 = k + 16 ^ j := by
  have hv := oS_valid (J := J) (j := j) hk hJ hj
  have h2 := two_oq (J := J) hk hJ
  have hd := Nat.div_add_mod (oq J k) (16 ^ j)
  have hs := pow_split hj
  have hp : 0 < 16 ^ j := Nat.pow_pos (by decide)
  unfold oS
  generalize oq J k / 16 ^ j = Q at hd hv ⊢
  generalize oq J k % 16 ^ j = r at hd ⊢
  generalize oq J k = q at h2 hd
  rw [hs] at h2
  generalize 16 ^ (J - j) = M at h2 hv ⊢
  generalize 16 ^ j = a at hp hd h2 ⊢
  have e : a * (2 * Q + 1 - M) + a * M = a * (2 * Q) + a := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hv, Nat.mul_add, Nat.mul_one]
  rw [Nat.mul_left_comm a 2 Q] at e
  omega

/-- `S_0 = k`. -/
theorem oS_zero {J k : Nat} (hk : k % 2 = 1) (hJ : 1 ≤ J) : oS J k 0 = k := by
  have := oS_mul (J := J) (j := 0) hk hJ (Nat.zero_le _)
  simp only [Nat.pow_zero, Nat.mod_one, Nat.one_mul] at this
  omega

/-- `S_j = 16 S_{j+1} + d_j`, with `d_j = 2 e_j - 15`. -/
theorem oS_step {J k j : Nat} (hk : k % 2 = 1) (hj : j < J) :
    oS J k j + 15 = 16 * oS J k (j + 1) + 2 * oe J k j := by
  have hv := oS_valid (J := J) (j := j) hk (by omega) (Nat.le_of_lt hj)
  have hv' := oS_valid (J := J) (j := j + 1) hk (by omega) hj
  have hq : oq J k / 16 ^ j = 16 * (oq J k / 16 ^ (j + 1)) + oe J k j := by
    rw [oe, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    have := Nat.div_add_mod (oq J k / 16 ^ j) 16
    omega
  have hM : 16 ^ (J - j) = 16 * 16 ^ (J - (j + 1)) := by
    rw [show J - j = J - (j + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  unfold oS
  rw [hq, hM] at hv ⊢
  omega

theorem oS_odd {J k j : Nat} (hk : k % 2 = 1) (hj : j < J) : oS J k j % 2 = 1 := by
  have := oS_step hk hj
  omega

theorem oS_pos {J k j : Nat} (hk : k % 2 = 1) (hj : j < J) : 1 ≤ oS J k j := by
  have := oS_odd hk hj
  omega

/-- `S_j ≤ k / 16^j + 1`. -/
theorem oS_le {J k j : Nat} (hk : k % 2 = 1) (hJ : 1 ≤ J) (hj : j ≤ J) :
    oS J k j ≤ k / 16 ^ j + 1 := by
  have h := oS_mul hk hJ hj
  have hp : 0 < 16 ^ j := Nat.pow_pos (by decide)
  have h1 : oS J k j * 16 ^ j ≤ k + 16 ^ j := by rw [Nat.mul_comm]; omega
  have h2 : oS J k j ≤ (k + 16 ^ j) / 16 ^ j := (Nat.le_div_iff_mul_le hp).mpr h1
  rwa [Nat.add_div_right _ hp] at h2

/-- For `j ≥ 1`, `S_j ≤ k / 16 + 1`. -/
theorem oS_le_16 {J k j : Nat} (hk : k % 2 = 1) (hj : j ≤ J) (h1 : 1 ≤ j) : oS J k j ≤ k / 16 + 1 := by
  have := oS_le hk (by omega) hj
  have : k / 16 ^ j ≤ k / 16 := Nat.div_le_div_left (by
    calc 16 = 16 ^ 1 := rfl
      _ ≤ 16 ^ j := Nat.pow_le_pow_right (by decide) h1) (by decide)
  omega

/-- The top window is 8, its digit 1, for `k ≤ 2 · 16^(J-1)`. -/
theorem oe_top {J k : Nat} (hk : k % 2 = 1) (hJ : 1 ≤ J) (hkb : k ≤ 2 * 16 ^ (J - 1)) :
    oe J k (J - 1) = 8 ∧ oS J k (J - 1) = 1 := by
  have h2 := two_oq (J := J) hk hJ
  have hs : 16 ^ J = 16 * 16 ^ (J - 1) := by
    rw [show J = J - 1 + 1 by omega, Nat.pow_succ, Nat.add_sub_cancel, Nat.mul_comm]
  have hp : 0 < 16 ^ (J - 1) := Nat.pow_pos (by decide)
  have hQ : oq J k / 16 ^ (J - 1) = 8 := by
    rw [Nat.div_eq_iff hp]
    constructor <;> rw [hs] at h2 <;> omega
  refine ⟨by rw [oe, hQ], ?_⟩
  unfold oS
  rw [hQ, show J - (J - 1) = 1 by omega]

/-! ## Points -/

/-- The digit's point as an integer multiple. -/
theorem oddPt_zmul (P : Point C) (J k j : Nat) :
    oddPt C P J k j = zmul (2 * (oe J k j : Int) - 15) P := by
  unfold oddPt zmul
  by_cases h : 8 ≤ oe J k j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    congr 1; omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    congr 2; omega

theorem onCurve_oddPt (hC : Law C) {P : Point C} (hP : onCurve C P = true) (J k j : Nat) :
    onCurve C (oddPt C P J k j) = true := by
  unfold oddPt
  split
  · exact hC.onCurve_mul hP _
  · exact onCurve_negPt (hC.onCurve_mul hP _)

/-- An iteration's addition: `[16 S_{j+1}]P + [d_j]P = [S_j]P`. -/
theorem win_add (hC : Law C) {P : Point C} (hP : onCurve C P = true) {J k j : Nat}
    (hk : k % 2 = 1) (hj : j < J) :
    Spec.Weierstrass.add (mul (16 * oS J k (j + 1)) P) (oddPt C P J k j) = mul (oS J k j) P := by
  have hs := oS_step hk hj
  have hpos := oS_pos hk hj
  unfold oddPt
  split
  · rw [hC.add_mul_mul hP]; congr 1; omega
  · rw [hC.add_mul_neg hP (by omega)]; congr 1; omega

/-- The loop's addition of digit `j`'s point to `[16 S_{j+1}]P`: the accumulator is not `O`, and the points differ. -/
theorem loop_noexc (hC : Law C) (hO : PrimeOrder C) {P : Point C} (hP : onCurve C P = true)
    (hP0 : P ≠ .infinity) (hn2 : C.n % 2 = 1) (hn32 : C.n % 32 < 17) (hnb : 128 ≤ C.n)
    {J k j : Nat} (hk : k % 2 = 1) (hkn : k < C.n) (hj : j + 1 < J) :
    mul (16 * oS J k (j + 1)) P ≠ .infinity ∧ mul (16 * oS J k (j + 1)) P ≠ oddPt C P J k j := by
  have hs := oS_step (J := J) (j := j) hk (by omega)
  have h1 := oS_pos (J := J) (j := j + 1) hk hj
  have he := oe_lt J k j
  have hS : oS J k j < C.n ∧ (1 ≤ j → oS J k j ≤ k / 16 + 1) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [oS_zero (J := J) hk (by omega)]; exact ⟨hkn, fun h => absurd h (by decide)⟩
    · have := oS_le_16 (J := J) hk (j := j) (by omega) hj1
      exact ⟨by omega, fun _ => this⟩
  generalize oS J k (j + 1) = s1 at hs h1 ⊢
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hd := hO P hP hP0 _ h
    have := OddWin.eq_of_dvd_lt (n := C.n) (x := ((16 * s1 : Nat) : Int)) (Int.natCast_dvd_natCast.mpr hd) (by omega) (by omega)
    omega
  · rw [oddPt_zmul, ← zmul_natCast] at h
    have hd := Window5.zmul_dvd hC hO hP hP0 h
    have := OddWin.eq_of_dvd_lt hd (by omega) (by omega)
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [oS_zero (J := J) hk (by omega)] at hs
      have h2 := two_oq (J := J) hk (by omega)
      have hp : 16 ^ J = 32 * (16 ^ (J - 2) * 8) := by
        rw [show J = J - 2 + 2 by omega, Nat.pow_add, Nat.add_sub_cancel]; omega
      have : oe J k 0 = oq J k % 16 := by simp [oe]
      omega
    · have := hS.2 hj1
      omega

/-- The table's entry for a digit: the multiple `2 ix + 1` is the digit's, up to its sign. -/
def ix (e : Nat) : Nat := if 8 ≤ e then e - 8 else 7 - e

/-- The entry is the digit's point, with its `y` negated for a negative digit. -/
theorem ent_pt {P : Point C} {J k j : Nat} {x y y' : Fe C} (hy : y' = if 8 ≤ oe J k j then y else -y) (h : InvJ C x y 1 (mul (2 * ix (oe J k j) + 1) P)) :
    InvJ C x y' 1 (oddPt C P J k j) := by
  have hlt := oe_lt J k j
  unfold oddPt
  unfold ix at h
  generalize oe J k j = v at *
  by_cases hv : 8 ≤ v
  · have t := eq_true hv
    rw [ite_eq_left_of_eq_true _ _ t] at h hy ⊢
    rw [hy, show 2 * v - 15 = 2 * (v - 8) + 1 by omega]; exact h
  · have t := eq_false hv
    rw [ite_eq_right_of_eq_false _ _ t] at h hy ⊢
    rw [hy, show 15 - 2 * v = 2 * (7 - v) + 1 by omega]; exact h.negY

/-- The recoded scalar's windows but the top one are in the scalar's bits from the first. -/
theorem oe_bits {J k j : Nat} (hk : k % 2 = 1) (hj : j + 1 < J) : oe J k j = k / 2 / 16 ^ j % 16 := by
  have e : oq J k = k / 2 + 16 ^ (J - 1 - j - 1) * 8 * 16 * 16 ^ j := by
    have h2 := two_oq (J := J) hk (by omega)
    have : 16 ^ J = 16 * (16 ^ (J - 1 - j - 1) * 16 * 16 ^ j) := by
      rw [← Nat.pow_succ, ← Nat.pow_add, Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
    rw [Nat.mul_assoc (16 ^ _) 8 16, show 8 * 16 = 16 * 8 from rfl, ← Nat.mul_assoc (16 ^ _) 16 8, Nat.mul_assoc _ 8, Nat.mul_comm 8, ← Nat.mul_assoc]
    omega
  rw [oe, e, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.add_mul_mod_self_right]

end VG.Proof.Weierstrass.Odd4
