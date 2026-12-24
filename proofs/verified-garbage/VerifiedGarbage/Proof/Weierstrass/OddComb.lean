module

public import VerifiedGarbage.Proof.Weierstrass.Booth
public import VerifiedGarbage.Proof.Weierstrass.JacMadd
import VerifiedGarbage.Proof.Weierstrass.JacAdd
import VerifiedGarbage.Proof.Framework.PowLit

/-!
# Multiples of the generator from the lowest digit: the mathematics

`k G` as the sum of 75 signed digits of seven bits' entries of the comb's tables, from the lowest. The digits are those of an odd number: none of
their sums is the point at infinity, and no addition is of a point and itself, so it needs no checks.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.OddComb

open VG Spec.Weierstrass VG.Proof.Weierstrass

/-- `x`, or `-x`. -/
def sgn {m : Nat} (b : Bool) (x : Fin m) : Fin m := if b then -x else x

/-- A point in Jacobian coordinates. -/
structure J3 (m : Nat) where
  X : Fin m
  Y : Fin m
  Z : Fin m

section
variable {m : Nat} [NeZero m]

/-- `A` and the point for which `R` and `P` are. -/
def J3.next (A : J3 m) (R P : Fin m) : J3 m :=
  let X := R * R - P * P * P - 2 * (A.X * (P * P))
  ⟨X, R * (A.X * (P * P) - X) - A.Y * (P * P * P), A.Z * P⟩

end

theorem J3.next_eq {m : Nat} [NeZero m] (A : J3 m) (x y : Fin m) :
    let B := A.next (A.Z * A.Z * A.Z * y - A.Y) (A.Z * A.Z * x - A.X); (B.X, B.Y, B.Z) = maddJF A.X A.Y A.Z x y := by
  obtain ⟨X, Y, Z⟩ := A
  simp only [J3.next, maddJF, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind -lia

/-- Booth's digit `j` and its sign, from the bits of `2 k` from `7 j` on. -/
def dbits (k j : Nat) : Nat := 2 * k / 2 ^ (7 * j) % 256

theorem dbits_car (k j : Nat) : bcar 7 k (j + 1) = dbits k j / 128 ∧ combWin 7 k j = dbits k j / 2 ∧ bcar 7 k j = dbits k j % 2 := by
  have h1 : combWin 7 k j = dbits k j / 2 := by
    unfold dbits combWin
    rw [show 256 = 2 * 2 ^ 7 from rfl, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ (7 * j)), ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (by decide)]
  refine ⟨?_, h1, ?_⟩
  · rw [bcar_succ (by decide), h1, Nat.div_div_eq_div_mul]
  · unfold dbits bcar
    rw [Nat.mod_mod_of_dvd _ (by decide)]
    cases j with
    | zero => simp
    | succ j =>
      rw [ite_eq_right (by omega), show 7 * (j + 1) = 7 * (j + 1) - 1 + 1 by omega, Nat.pow_succ, Nat.mul_comm (2 ^ _), ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (by decide), Nat.add_sub_cancel]

theorem dbits_mag (k j : Nat) : bmag 7 k j = if 128 ≤ dbits k j then (256 - dbits k j) / 2 else (dbits k j + 1) / 2 := by
  obtain ⟨h1, h2, h3⟩ := dbits_car k j
  have : dbits k j < 256 := Nat.mod_lt _ (by decide)
  rw [bmag_eq (by decide), h1, h2, h3]
  split <;> split <;> omega

/-- The entry that digit `j` selects, if any. -/
def ei (k j : Nat) : Nat := if bmag 7 k j = 0 then 63 else bmag 7 k j - 1

theorem ei_lt (k j : Nat) : ei k j < 64 := by
  have : bmag 7 k j ≤ 64 := bmag_le (by decide) k j
  unfold ei; split <;> omega

section
variable {C : Curve}

/-- A partial sum of an odd number's digits is odd. -/
theorem bpart_odd {k j : Nat} (hk : k % 2 = 1) (hj : 1 ≤ j) : bpart 7 k j % 2 = 1 := by
  have h2 : 2 ^ (7 * j) = 2 * 2 ^ (7 * j - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  unfold bpart
  have h3 : k % 2 ^ (7 * j) % 2 = 1 := by rw [h2, Nat.mod_mul_right_mod, hk]
  have h4 : 2 ^ (7 * j) * bcar 7 k j = 2 * (2 ^ (7 * j - 1) * bcar 7 k j) := by rw [h2, Nat.mul_assoc]
  rw [h4]
  omega

/-- None of them is the point at infinity. -/
theorem bpart_ne (hC : Law C) (hG : onCurve C (G C) = true) {J kmax : Nat} (hB : BoothOk C 7 J kmax) {t : Nat} (ht : 7 * (J - 1) ≤ t) (hn : 2 ^ t ≤ C.n) {k j : Nat} (hk : k % 2 = 1) (hj : 1 ≤ j) (hj' : j < J) :
    zmul (bpart 7 k j) (G C) ≠ .infinity := fun h => by
  have e : zmul (0 : Int) (G C) = .infinity := by simp [zmul, Spec.Weierstrass.mul]
  have hd := hC.zmul_dvd hG hB.n hB.n0 hB.cop (h.trans e.symm)
  have ha := bpart_abs_le (w := 7) (by decide) k hj
  have ho := bpart_odd hk hj
  have hp : 2 ^ (7 * j - 1) < 2 ^ t := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [Int.sub_zero] at hd
  have : bpart 7 k j = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by rw [Int.natAbs_natCast]; exact Nat.lt_of_le_of_lt ha (Nat.lt_of_lt_of_le hp hn))
  rw [this] at ho
  exact absurd ho (by decide)

/-- The entry of a digit, with its sign, is the digit's multiple. -/
theorem ent_rep {x y : Fe C} {k j : Nat} (h : Rep C x y 1 (combPtW C 7 j (bmag 7 k j))) :
    Rep C x (sgn (decide (bcar 7 k (j + 1) = 1)) y) 1 (bentry C 7 k j) := by
  unfold bentry sgn
  by_cases h1 : bcar 7 k (j + 1) = 1
  · rw [ite_eq_left h1, decide_eq_true h1, ite_eq_left rfl]; exact h.negY
  · rw [ite_eq_right h1, decide_eq_false h1, ite_eq_right (by decide)]; exact h

theorem rep1 (hC : Law C) {x y : Fe C} {Q : Point C} (h : Rep C x y 1 Q) : Q = .affine x y := by
  cases Q with
  | infinity => exact absurd h.2.2 hC.one_ne_zero
  | affine a b => obtain ⟨_, h1, h2⟩ := h
                  rw [h1, h2, Lean.Grind.Semiring.mul_one, Lean.Grind.Semiring.mul_one]

/-- `[Σ_{i≤j} d_i 2^(wi)]G` from the sum below `j` and the entry `j`. -/
theorem bpart_succ_pt (hC : Law C) (hG : onCurve C (G C) = true) {w : Nat} (hw : 1 ≤ w) (k j : Nat) :
    zmul (bpart w k (j + 1)) (G C) = Spec.Weierstrass.add (zmul (bpart w k j) (G C)) (bentry C w k j) := by
  rw [bentry_eq hw, hC.add_zmul hG, bpart_succ]

/-- The accumulator and its `R` and `P` are of the sum up to digit `j`. -/
def Sum (C : Curve) (k j : Nat) (z : Bool) (A : J3 C.p) (R P : Fe C) : Prop :=
  let B := if z then A else A.next R P; InvJ C B.X B.Y B.Z (zmul (bpart 7 k j) (G C))

theorem sum_next (hC : Law C) (ha : AM3 C) (hG : onCurve C (G C) = true) {J kmax : Nat} (hB : BoothOk C 7 J kmax) {t : Nat} (ht : 7 * (J - 1) ≤ t) (hn : 2 ^ t ≤ C.n) {k j : Nat} (hk : k % 2 = 1) (hkm : k < kmax)
    (hj : 1 ≤ j) (hj' : j < J) {B : J3 C.p} (h : InvJ C B.X B.Y B.Z (zmul (bpart 7 k j) (G C))) {x y : Fe C} (he : bmag 7 k j ≠ 0 → Rep C x y 1 (bentry C 7 k j)) :
    Sum C k (j + 1) (decide (bmag 7 k j = 0)) B (B.Z * B.Z * B.Z * y - B.Y) (B.Z * B.Z * x - B.X) := by
  unfold Sum
  by_cases h0 : bmag 7 k j = 0
  · rw [decide_eq_true h0, ite_eq_left rfl, bpart_succ, show bdig 7 k j = 0 from Int.natAbs_eq_zero.1 h0, Int.zero_mul, Int.add_zero]; exact h
  · rw [decide_eq_false h0, ite_eq_right (by decide), bpart_succ_pt hC hG (by decide), rep1 hC (he h0)]
    have e := J3.next_eq B x y
    have ne : zmul (bpart 7 k j) (G C) ≠ bentry C 7 k j := by
      rw [bentry_eq (by decide)]; exact booth_ne hC hG hB.n hB.n0 hB.cop hB.safe (by decide) hB.J2 hB.kmax hkm hj hj' h0
    have on : onCurve C (bentry C 7 k j) = true := by rw [bentry_eq (by decide)]; exact hC.onCurve_zmul hG _
    rw [rep1 hC (he h0)] at ne on
    have := InvJ.madd hC ha (hC.onCurve_zmul hG _) on h (fun hz => bpart_ne hC hG hB ht hn hk hj hj' (InvJ.eq_infinity (hz ▸ h))) ne
    rw [← e] at this
    exact this
end

section
variable {C : Curve}

/-- What the sums need of the curve, the tables and the scalar. -/
structure Hyp (C : Curve) (J kmax : Nat) (xy : Nat → Nat → Fe C × Fe C) (k : Nat) : Prop where
  law : Law C
  am3 : AM3 C
  gen : onCurve C (G C) = true
  booth : BoothOk C 7 J kmax
  ord : ∃ t, 7 * (J - 1) ≤ t ∧ 2 ^ t ≤ C.n
  odd : k % 2 = 1
  lt : k < kmax
  rep : ∀ j < J, ∀ e < 64, Rep C (xy j e).1 (xy j e).2 1 (combPtW C 7 j (e + 1))

variable {J kmax : Nat} {xy : Nat → Nat → Fe C × Fe C} {k : Nat}

theorem Hyp.ent (h : Hyp C J kmax xy k) {j : Nat} (hj : j < J) (h0 : bmag 7 k j ≠ 0) :
    Rep C (xy j (ei k j)).1 (sgn (decide (bcar 7 k (j + 1) = 1)) (xy j (ei k j)).2) 1 (bentry C 7 k j) := by
  have := h.rep j hj (ei k j) (ei_lt k j)
  rw [show ei k j + 1 = bmag 7 k j by unfold ei; rw [ite_eq_right h0]; omega] at this
  exact ent_rep this

/-- The first digit's entry. -/
theorem Hyp.fst' (h : Hyp C J kmax xy k) {x y : Fe C} (e : bmag 7 k 0 ≠ 0 → Rep C x y 1 (bentry C 7 k 0)) : InvJ C x y 1 (zmul (bpart 7 k (0 + 1)) (G C)) := by
  have b0 : bmag 7 k 0 ≠ 0 := fun h0 => by
    have h1 := bpart_odd (j := 1) h.odd (Nat.le_refl 1)
    rw [bpart_succ, bpart_zero, show bdig 7 k 0 = 0 from Int.natAbs_eq_zero.1 h0] at h1
    exact absurd h1 (by decide)
  rw [bpart_succ_pt h.law h.gen (by decide), bpart_zero, show zmul (0 : Int) (G C) = .infinity by simp [zmul, Spec.Weierstrass.mul], infinity_add', rep1 h.law (e b0)]
  exact InvJ.affine h.law _ _

theorem Hyp.fst (h : Hyp C J kmax xy k) : InvJ C (xy 0 (ei k 0)).1 (sgn (decide (bcar 7 k (0 + 1) = 1)) (xy 0 (ei k 0)).2) 1 (zmul (bpart 7 k (0 + 1)) (G C)) :=
  h.fst' (h.ent (Nat.lt_of_lt_of_le (by decide) h.booth.J2))

/-- The next sum. -/
theorem Hyp.next (h : Hyp C J kmax xy k) {i : Nat} (hi : i + 1 < J) {B : J3 C.p} (hB : InvJ C B.X B.Y B.Z (zmul (bpart 7 k (i + 1)) (G C))) :
    Sum C k (i + 2) (decide (bmag 7 k (i + 1) = 0)) B (B.Z * B.Z * B.Z * sgn (decide (bcar 7 k (i + 1 + 1) = 1)) (xy (i + 1) (ei k (i + 1))).2 - B.Y)
      (B.Z * B.Z * (xy (i + 1) (ei k (i + 1))).1 - B.X) := by
  obtain ⟨t, ht, hn⟩ := h.ord
  exact sum_next h.law h.am3 h.gen h.booth ht hn h.odd h.lt (by omega) hi hB fun h0 => h.ent hi h0

/-- An even multiple of the generator, by an odd one's reflection. -/
theorem mul_neg_n (hC : Law C) (hG : onCurve C (G C) = true) (hn : mul C.n (G C) = .infinity) {k : Nat} (hk : k < C.n) : negPt (mul (C.n - k) (G C)) = mul k (G C) := by
  obtain ⟨A, _, f, hf⟩ := hC.group
  have h0 : mul 0 (G C) = .infinity := by rw [Spec.Weierstrass.mul]; simp
  have hinf : f .infinity = 0 := by
    have := hf.mul hG 0
    rwa [h0, Int.natCast_zero, Lean.Grind.IntModule.zero_zsmul] at this
  have hng : (C.n : Int) • f (G C) = 0 := by rw [← hf.mul hG, hn, hinf]
  have e : ((C.n - k : Nat) : Int) • f (G C) + (k : Int) • f (G C) = 0 := by
    rw [← Lean.Grind.IntModule.add_zsmul, ← hng]; congr 1; omega
  apply hf.inj (onCurve_negPt (hC.onCurve_mul hG _)) (hC.onCurve_mul hG _)
  rw [hf.neg (hC.onCurve_mul hG _), hf.mul hG, hf.mul hG]
  grind

/-- The projective coordinates, all times `c`. -/
theorem out_rep (hC : Law C) {c : Fe C} (h2 : c ≠ 0) {X Y Z x y z : Fe C} {Q : Point C} (h : InvJ C X Y Z Q) (hQ : Q ≠ .infinity)
    (hx : x = c * (X * (Z * Z * Z))) (hy : y = c * (Y * (Z * Z))) (hz : z = c * (Z * Z * (Z * Z * Z))) : Rep C x y z Q := by
  have hZ : Z ≠ 0 := fun h0 => hQ ((h.z_zero_iff hC).1 h0)
  subst hx hy hz
  exact Rep.of_cross hC (h.rep_of_ne hZ) (hC.mul_ne_zero h2 (hC.mul_ne_zero (hC.mul_ne_zero hZ hZ) (hC.mul_ne_zero (hC.mul_ne_zero hZ hZ) hZ)))
    (by grind -lia) (by grind -lia)

/-- The odd scalar for `k`. -/
def Od (n k k' : Nat) : Prop := k' = if k % 2 = 1 then k else n - k

theorem Od.odd {n k k' : Nat} (hn : n % 2 = 1) (h : Od n k k') (hk : 0 < k ∧ k < n) : k' % 2 = 1 ∧ k' < n := by
  unfold Od at h
  split at h <;> omega

theorem res_rep {k' : Nat} (h : Hyp C J kmax xy k') {c : Fe C} (hc : c ≠ 0) (hn : C.n % 2 = 1) (h0 : 0 < k) (h1 : k < C.n) (hO : Od C.n k k') {A : J3 C.p}
    (hA : InvJ C A.X A.Y A.Z (zmul (bpart 7 k' J) (G C))) {x y z y' : Fe C}
    (hx : x = c * (A.X * (A.Z * A.Z * A.Z))) (hy : y = c * (A.Y * (A.Z * A.Z))) (hz : z = c * (A.Z * A.Z * (A.Z * A.Z * A.Z))) (hy' : y' = if k % 2 = 1 then y else -y) :
    Rep C x y' z (mul k (G C)) := by
  have V := hO.odd hn ⟨h0, h1⟩
  have hJ := h.booth.J2
  rw [bpart_top (by omega) (Nat.lt_of_lt_of_le h.lt h.booth.kmax), zmul_natCast] at hA
  have hne : mul k' (G C) ≠ .infinity := fun hi => by
    have e : zmul (0 : Int) (G C) = .infinity := by simp [zmul, Spec.Weierstrass.mul]
    have hd := h.law.zmul_dvd h.gen h.booth.n h.booth.n0 h.booth.cop (((zmul_natCast k' _).trans hi).trans e.symm)
    rw [Int.sub_zero] at hd
    have := Nat.le_of_dvd (by have := V.1; omega) (Int.natCast_dvd_natCast.1 hd)
    exact absurd V.2 (Nat.not_lt.2 this)
  have r := out_rep h.law hc hA hne hx hy hz
  unfold Od at hO
  by_cases ho : k % 2 = 1
  · rw [ite_eq_left ho] at hO hy'
    rw [hy', ← hO]; exact r
  · rw [ite_eq_right ho] at hO hy'
    rw [hy', ← mul_neg_n h.law h.gen h.booth.n h1, show C.n - k = k' from hO.symm]
    exact r.negY
end

end VG.Proof.Weierstrass.OddComb
