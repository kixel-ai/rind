module

public import VerifiedGarbage.Proof.Weierstrass.OddComb
public import VerifiedGarbage.Proof.Weierstrass.JacAdd
import VerifiedGarbage.Proof.Framework.PowLit

-- separate module: the mathematics, which no target's code is in

/-!
# Multiples of the generator from the lowest digit, in two halves: the mathematics

`k G` for an odd `k` as two sums of the digits of `k + 2` (`OddComb.lean`): of the lowest `D + 1`, and of `-2` and the
other `D`. Neither is ever the point at infinity, or the entry that is added to it, nor are the two equal.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.OddComb

open VG Spec.Weierstrass VG.Proof.Weierstrass

section
variable {C : Curve}

/-- The accumulator and its `R` and `P` are of `N G`. -/
def SumZ (C : Curve) (N : Int) (z : Bool) (A : J3 C.p) (R P : Fe C) : Prop :=
  let B := if z then A else A.next R P; InvJ C B.X B.Y B.Z (zmul N (G C))

/-- The second sum, of `-2` and `i` digits from `D + 1`. -/
def upper (D K i : Nat) : Int := bpart 7 K (D + 1 + i) - bpart 7 K (D + 1) - 2

theorem bpart_mod4 {k j : Nat} (hj : 1 ≤ j) : ∃ q : Int, bpart 7 k j = k + 4 * q := by
  have h2 : 2 ^ (7 * j) = 4 * 2 ^ (7 * j - 2) := by rw [show 4 = 2 ^ 2 from rfl, ← Nat.pow_add]; congr 1; omega
  have h := Nat.div_add_mod k (2 ^ (7 * j))
  have h' : (k : Int) = (2 ^ (7 * j) * (k / 2 ^ (7 * j)) : Nat) + (k % 2 ^ (7 * j) : Nat) := by rw [← Int.natCast_add, h]
  unfold bpart
  refine ⟨-((2 ^ (7 * j - 2) * (k / 2 ^ (7 * j)) : Nat) : Int) - ((2 ^ (7 * j - 2) * bcar 7 k j : Nat) : Int), ?_⟩
  rw [h']
  generalize k / 2 ^ (7 * j) = a at *
  generalize k % 2 ^ (7 * j) = b at *
  rw [h2]
  push_cast
  grind

/-- Twice an odd number below `2 n` is no multiple of an odd `n`. -/
theorem not_dvd {n : Nat} (hn : n % 2 = 1) {x : Int} (hx : x % 4 = 2) (hl : x.natAbs < 2 * n) : ¬ (n : Int) ∣ x := fun ⟨c, hc⟩ => by
  have h1 : x.natAbs = n * c.natAbs := by rw [hc, Int.natAbs_mul, Int.natAbs_natCast]
  have h2 : c.natAbs < 2 := by
    refine Nat.lt_of_mul_lt_mul_left (a := n) ?_
    rw [← h1, Nat.mul_comm]; exact hl
  rcases (by omega : c.natAbs = 0 ∨ c.natAbs = 1) with h | h <;> rw [h] at h1 <;> omega

/-- What the two sums need of the curve, the tables and the scalar, besides `Hyp`. -/
structure Two (n D : Nat) : Prop where
  odd : n % 2 = 1
  big : 2 ^ (7 * (2 * D) + 2) ≤ n
  low : 2 ^ (7 * (D + 1)) < (n + 2) % 2 ^ (7 * (D + 1)) * 2
  D : 2 ≤ D

variable {D kmax : Nat} {xy : Nat → Nat → Fe C × Fe C} {k : Nat}

theorem Two.small {n : Nat} (h : Two n D) : 2 ^ (7 * (D + 1) - 1) + 2 ≤ 2 ^ (7 * (2 * D)) := by
  have hD := h.D
  have h1 : 2 ^ (7 * (D + 1) - 1) ≤ 2 ^ (7 * (2 * D) - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ (7 * (2 * D)) = 2 * 2 ^ (7 * (2 * D) - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have h3 : 2 ^ 1 ≤ 2 ^ (7 * (2 * D) - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem abs2 {j : Nat} (hj : 1 ≤ j) (hj' : j ≤ 2 * D) : (bpart 7 k j).natAbs ≤ 2 ^ (7 * (2 * D)) :=
  Nat.le_trans (bpart_abs_le (by decide) k hj) (Nat.pow_le_pow_right (by decide) (by omega))

theorem upper4 (i : Nat) : upper D k i % 4 = 2 := by
  obtain ⟨a, ha⟩ := bpart_mod4 (k := k) (j := D + 1 + i) (by omega)
  obtain ⟨b, hb⟩ := bpart_mod4 (k := k) (j := D + 1) (by omega)
  unfold OddComb.upper
  omega

/-- The second sum is never a multiple of `n`, nor is its difference to the next entry. -/
theorem Two.upper_ne {n : Nat} (h : Two n D) (hk : k ≤ n + 1) (htop : bpart 7 k (2 * D + 1) = k) {i : Nat} (hi : i ≤ D) :
    ¬ (n : Int) ∣ OddComb.upper D k i ∧ (i < D → ¬ (n : Int) ∣ OddComb.upper D k i - bdig 7 k (D + 1 + i) * ((2 ^ (7 * (D + 1 + i)) : Nat) : Int)) := by
  have hb := h.big
  have hs := h.small
  have hD := h.D
  rw [Nat.pow_succ, Nat.pow_succ] at hb
  have h1 := bpart_abs_le (w := 7) (by decide) k (j := D + 1) (by omega)
  have up := upper4 (D := D) (k := k) i
  have top : (bpart 7 k (D + 1 + i)).natAbs ≤ n + 1 := by
    by_cases e : i = D
    · subst e; rw [show i + 1 + i = 2 * i + 1 by omega, htop, Int.natAbs_natCast]; exact hk
    · have := abs2 (D := D) (k := k) (j := D + 1 + i) (by omega) (by omega); omega
  refine ⟨not_dvd h.odd up ?_, fun hi' => not_dvd h.odd ?_ ?_⟩
  · unfold OddComb.upper; omega
  · have e : 2 ^ (7 * (D + 1 + i)) = 4 * 2 ^ (7 * (D + 1 + i) - 2) := by rw [show 4 = 2 ^ 2 from rfl, ← Nat.pow_add]; congr 1; omega
    rw [e, Int.natCast_mul, Int.mul_left_comm]
    generalize bdig 7 k _ * _ = z
    omega
  · have e := bpart_succ 7 k (D + 1 + i)
    have h2 := abs2 (D := D) (k := k) (j := D + 1 + i) (by omega) (by omega)
    have h3 : (bpart 7 k (D + 1 + i + 1)).natAbs ≤ n + 1 := by
      by_cases e : i + 1 = D
      · subst e; rw [show i + 1 + 1 + i + 1 = 2 * (i + 1) + 1 by omega, htop, Int.natAbs_natCast]; exact hk
      · have := abs2 (D := D) (k := k) (j := D + 1 + i + 1) (by omega) (by omega); omega
    unfold OddComb.upper
    omega
/-- The two sums are not equal modulo `n`: half their sum is too large for the first. -/
theorem Two.ne_same {n k : Nat} (h : Two n D) (h0 : 0 < k) (hk : k < n) (ho : (k + 2) % 2 = 1) {u : Int} (hu : bpart 7 (k + 2) (D + 1) + u = k) {c : Int}
    (hc : bpart 7 (k + 2) (D + 1) - u = n * c) : False := by
  have hb := h.big
  have hs := h.small
  have hl := h.low
  have hD := h.D
  have h1 := bpart_abs_le (w := 7) (by decide) (k + 2) (j := D + 1) (by omega)
  have h2 : 2 ^ (7 * (D + 1)) = 2 * 2 ^ (7 * (D + 1) - 1) := by rw [← Nat.pow_succ']; congr 1
  rw [Nat.pow_succ, Nat.pow_succ] at hb
  have hx : (2 * bpart 7 (k + 2) (D + 1) - k).natAbs = n * c.natAbs := by
    rw [show 2 * bpart 7 (k + 2) (D + 1) - k = n * c by omega, Int.natAbs_mul, Int.natAbs_natCast]
  have hc2 : c.natAbs < 2 := by
    refine Nat.lt_of_mul_lt_mul_left (a := n) ?_
    rw [← hx]; omega
  have hb1 := bcar_le 7 (k + 2) (D + 1)
  have hP : bpart 7 (k + 2) (D + 1) = (((k + 2) % 2 ^ (7 * (D + 1)) : Nat) : Int) - ((2 ^ (7 * (D + 1)) * bcar 7 (k + 2) (D + 1) : Nat) : Int) := rfl
  have hm := Nat.div_add_mod (k + 2) (2 ^ (7 * (D + 1)))
  have hlt := Nat.mod_lt (k + 2) (Nat.two_pow_pos (7 * (D + 1)))
  generalize 2 ^ (7 * (D + 1)) = M at *
  generalize bpart 7 (k + 2) (D + 1) = P at *
  rcases (by omega : c.natAbs = 0 ∨ c.natAbs = 1) with e | e <;> rw [e] at hx
  · omega
  rcases (by omega : bcar 7 (k + 2) (D + 1) = 0 ∨ bcar 7 (k + 2) (D + 1) = 1) with e1 | e1 <;> rw [e1] at hP
  · omega
  have e2 : n + 2 = M * ((k + 2) / M + 1) + P.natAbs := by rw [Nat.mul_succ]; omega
  rw [e2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hl
  omega

/-- The scalar is odd, below the order, and two less than the digits' number. -/
structure Hyp2 (C : Curve) (D kmax : Nat) (xy : Nat → Nat → Fe C × Fe C) (k : Nat) : Prop where
  hyp : Hyp C (2 * D + 1) kmax xy (k + 2)
  two : Two C.n D
  lt : k < C.n

theorem Hyp2.top (h : Hyp2 C D kmax xy k) : bpart 7 (k + 2) (2 * D + 1) = (k + 2 : Nat) :=
  bpart_top (by omega) (Nat.lt_of_lt_of_le h.hyp.lt h.hyp.booth.kmax)

theorem Hyp2.ne0 (h : Hyp2 C D kmax xy k) {i : Nat} (hi : i ≤ D) : zmul (upper D (k + 2) i) (G C) ≠ .infinity := fun e => by
  have e0 : zmul (0 : Int) (G C) = .infinity := by simp [zmul, Spec.Weierstrass.mul]
  have hd := h.hyp.law.zmul_dvd h.hyp.gen h.hyp.booth.n h.hyp.booth.n0 h.hyp.booth.cop (e.trans e0.symm)
  rw [Int.sub_zero] at hd
  exact (h.two.upper_ne (by have := h.lt; omega) h.top hi).1 hd

/-- `-2 G`, from the first table's second entry. -/
theorem Hyp2.two_neg (h : Hyp2 C D kmax xy k) : InvJ C (xy 0 1).1 (-(xy 0 1).2) 1 (zmul (upper D (k + 2) 0) (G C)) := by
  have r := (h.hyp.rep 0 (by omega) 1 (by decide)).negY
  have e : negPt (combPtW C 7 0 (1 + 1)) = zmul (upper D (k + 2) 0) (G C) := by
    have e1 : upper D (k + 2) 0 = -2 := by unfold upper; rw [Nat.add_zero, Int.sub_self]; rfl
    rw [e1]
    unfold combPtW zmul
    simp
  rw [e] at r
  rw [rep1 h.hyp.law r]
  exact InvJ.affine h.hyp.law _ _

/-- The next of the second sums. -/
theorem Hyp2.next (h : Hyp2 C D kmax xy k) {i : Nat} (hi : i < D) {B : J3 C.p} (hB : InvJ C B.X B.Y B.Z (zmul (upper D (k + 2) i) (G C))) :
    let j := D + 1 + i
    SumZ C (upper D (k + 2) (i + 1)) (decide (bmag 7 (k + 2) j = 0)) B (B.Z * B.Z * B.Z * sgn (decide (bcar 7 (k + 2) (j + 1) = 1)) (xy j (ei (k + 2) j)).2 - B.Y)
      (B.Z * B.Z * (xy j (ei (k + 2) j)).1 - B.X) := by
  intro j
  have e : upper D (k + 2) (i + 1) = upper D (k + 2) i + bdig 7 (k + 2) j * ((2 ^ (7 * j) : Nat) : Int) := by
    have := bpart_succ 7 (k + 2) j
    unfold upper
    rw [show D + 1 + (i + 1) = j + 1 by omega, this]
    show _ = bpart 7 (k + 2) j - _ - 2 + _
    omega
  have he := h.hyp.ent (j := j) (by omega)
  unfold SumZ
  by_cases h0 : bmag 7 (k + 2) j = 0
  · rw [decide_eq_true h0, ite_eq_left rfl, e, show bdig 7 (k + 2) j = 0 from Int.natAbs_eq_zero.1 h0, Int.zero_mul, Int.add_zero]; exact hB
  · have r := rep1 h.hyp.law (he h0)
    have e' := J3.next_eq B (xy j (ei (k + 2) j)).1 (sgn (decide (bcar 7 (k + 2) (j + 1) = 1)) (xy j (ei (k + 2) j)).2)
    have ne : zmul (upper D (k + 2) i) (G C) ≠ bentry C 7 (k + 2) j := fun e => by
      rw [bentry_eq (by decide)] at e
      exact (h.two.upper_ne (by have := h.lt; omega) h.top (Nat.le_of_lt hi)).2 hi (h.hyp.law.zmul_dvd h.hyp.gen h.hyp.booth.n h.hyp.booth.n0 h.hyp.booth.cop e)
    have on : onCurve C (bentry C 7 (k + 2) j) = true := by rw [bentry_eq (by decide)]; exact h.hyp.law.onCurve_zmul h.hyp.gen _
    rw [decide_eq_false h0, ite_eq_right (by decide), e, ← h.hyp.law.add_zmul h.hyp.gen, ← bentry_eq (by decide), r]
    rw [r] at ne on
    have := InvJ.madd h.hyp.law h.hyp.am3 (h.hyp.law.onCurve_zmul h.hyp.gen _) on hB (fun hz => h.ne0 (Nat.le_of_lt hi) (InvJ.eq_infinity (hz ▸ hB))) ne
    rw [← e'] at this
    exact this

/-- The two sums' sum. -/
def J3.add {m : Nat} [NeZero m] (A B : J3 m) : J3 m := let j := jacAddF A.X A.Y A.Z B.X B.Y B.Z; ⟨j.1, j.2.1, j.2.2⟩

theorem Hyp2.sum (h : Hyp2 C D kmax xy k) (h0 : 0 < k) {A B : J3 C.p} (hA : InvJ C A.X A.Y A.Z (zmul (bpart 7 (k + 2) (D + 1)) (G C))) (hB : InvJ C B.X B.Y B.Z (zmul (upper D (k + 2) D) (G C))) :
    InvJ C (A.add B).X (A.add B).Y (A.add B).Z (mul k (G C)) := by
  have law := h.hyp.law
  have gen := h.hyp.gen
  have dv {a b : Int} (e : zmul a (G C) = zmul b (G C)) := law.zmul_dvd gen h.hyp.booth.n h.hyp.booth.n0 h.hyp.booth.cop e
  have e0 : zmul (0 : Int) (G C) = .infinity := by simp [zmul, Spec.Weierstrass.mul]
  have lt := h.lt
  have hD := h.two.D
  have es : bpart 7 (k + 2) (D + 1) + upper D (k + 2) D = k := by
    have := h.top
    unfold upper
    rw [show D + 1 + D = 2 * D + 1 by omega]
    omega
  have add : Spec.Weierstrass.add (zmul (bpart 7 (k + 2) (D + 1)) (G C)) (zmul (upper D (k + 2) D) (G C)) = mul k (G C) := by
    rw [law.add_zmul gen, es, zmul_natCast]
  have hz1 : A.Z ≠ 0 := fun hz => by
    obtain ⟨t, ht, hn⟩ := h.hyp.ord
    exact bpart_ne law gen h.hyp.booth ht hn h.hyp.odd (j := D + 1) (by omega) (by omega) (InvJ.eq_infinity (hz ▸ hA))
  have hz2 : B.Z ≠ 0 := fun hz => h.ne0 (Nat.le_refl _) (InvJ.eq_infinity (hz ▸ hB))
  have on1 := law.onCurve_zmul gen (bpart 7 (k + 2) (D + 1))
  have on2 := law.onCurve_zmul gen (upper D (k + 2) D)
  have hh : B.X * (A.Z * A.Z) - A.X * (B.Z * B.Z) ≠ 0 := fun hx => by
    by_cases hy : B.Y * A.Z * (A.Z * A.Z) - A.Y * B.Z * (B.Z * B.Z) = 0
    · obtain ⟨c, hc⟩ := dv (InvJ.same law hA hB hz1 hz2 hx hy)
      exact h.two.ne_same h0 lt h.hyp.odd (by omega) hc
    · have := InvJ.opposite law on1 on2 hA hB hz1 hz2 hx hy
      rw [add, ← zmul_natCast, ← e0] at this
      have := dv this
      rw [Int.sub_zero] at this
      exact absurd (Nat.le_of_dvd h0 (Int.natCast_dvd_natCast.1 this)) (by omega)
  rw [← add]
  exact InvJ.add_ne law h.hyp.am3 on1 on2 hA hB hz1 hz2 hh

/-- `res_rep` for the sum. -/
theorem Hyp2.res_rep {k' : Nat} (h : Hyp2 C D kmax xy k') {c : Fe C} (hc : c ≠ 0) (h0 : 0 < k) (h1 : k < C.n) (hO : Od C.n k k') {A : J3 C.p} (hA : InvJ C A.X A.Y A.Z (mul k' (G C)))
    {x y z y' : Fe C} (hx : x = c * (A.X * (A.Z * A.Z * A.Z))) (hy : y = c * (A.Y * (A.Z * A.Z))) (hz : z = c * (A.Z * A.Z * (A.Z * A.Z * A.Z))) (hy' : y' = if k % 2 = 1 then y else -y) :
    Rep C x y' z (mul k (G C)) := by
  have V := hO.odd h.two.odd ⟨h0, h1⟩
  have lt := h.hyp.lt
  have H : Hyp C (2 * D + 1) kmax xy k' := { h.hyp with odd := V.1, lt := by omega }
  refine OddComb.res_rep H hc h.two.odd h0 h1 hO ?_ hx hy hz hy'
  rw [bpart_top (by omega) (Nat.lt_of_lt_of_le H.lt H.booth.kmax), zmul_natCast]
  exact hA
end

end VG.Proof.Weierstrass.OddComb
