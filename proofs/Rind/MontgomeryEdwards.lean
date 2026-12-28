module
public import Rind.X25519Ladder
public import Rind.Ed25519Group
@[expose] public section
open rind.edwards rind.spec.montgomery

/-!
# RFC 7748's ladder computes edwards25519's multiples

RFC 7748 §4.1 maps edwards25519 to curve25519 by `u = (1 + y) / (1 - y)`. The
portable `curve25519_x25519base` multiplies the base point on edwards25519 and
maps the result, and `rfcx25519_base` proves that this is `rfcx25519 k 9`,
which every backend's contract states.

The proof is Montgomery's on the Edwards curve. `IsU P S` says that the
projective coordinate `S` is the u of `P`. The ladder's doubling takes it to
`2 • P` (`IsU.dbl`), and its differential addition of points whose difference
has the affine coordinate `u` takes it to their sum (`IsU.add`), so the ladder
holds the u of `m • P` and `(m + 1) • P` for the bits `m` it has read
(`isU_loop`).
-/

namespace rind.spec

local notation "F" => ZMod p25519

/-- `S` is a projective u-coordinate of `P`: `U / W = (1 + y) / (1 - y)`, with
`W = 0` for the identity's `y = 1`. -/
def IsU (P : Point dF) (S : XZ F) : Prop :=
  (S.U ≠ 0 ∨ S.W ≠ 0) ∧ S.U * (1 - P.1.2) = S.W * (1 + P.1.2)

private theorem two_ne : (2 : F) ≠ 0 := Complete.two_ne_zero (d := dF)

/-- Such a coordinate is a nonzero multiple of `(1 + y, 1 - y)`. -/
theorem IsU.scale {P : Point dF} {S : XZ F} (h : IsU P S) :
    ∃ c : F, c ≠ 0 ∧ S.U = c * (1 + P.1.2) ∧ S.W = c * (1 - P.1.2) := by
  obtain ⟨hne, he⟩ := h
  have h2 := two_ne
  have hU : S.U = (S.U + S.W) / 2 * (1 + P.1.2) := by
    field_simp
    linear_combination he
  have hW : S.W = (S.U + S.W) / 2 * (1 - P.1.2) := by
    field_simp
    linear_combination -he
  refine ⟨(S.U + S.W) / 2, fun h0 => ?_, hU, hW⟩
  rw [h0, zero_mul] at hU hW
  exact hne.elim (· hU) (· hW)

theorem a24_d : (121666 : F) * dF = -121665 := by
  simp only [dF]
  decide +kernel

private theorem a24_succ_ne : (121666 : F) ≠ 0 := by
  rw [show (121666 : F) = ((121666 : ℕ) : F) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
  decide +kernel

/-- The ladder's doubling is the group's. -/
theorem IsU.dbl {P : Point dF} {S : XZ F} (h : IsU P S) : IsU (P + P) (XZ.dbl 121665 S) := by
  obtain ⟨c, hc, hU, hW⟩ := h.scale
  have h2 := two_ne
  obtain ⟨⟨x, y⟩, hP⟩ := P
  have hm := one_sub_ne_zero hP hP
  have hC : -x ^ 2 + y ^ 2 = 1 + dF * x ^ 2 * y ^ 2 := hP
  have h16 : (16 : F) ≠ 0 := by
    rw [show (16 : F) = 2 ^ 4 by norm_num]; exact pow_ne_zero 4 h2
  have eU : (XZ.dbl 121665 S).U = 16 * c ^ 4 * y ^ 2 := by
    simp only [XZ.dbl, hU, hW]; ring
  have eW : (XZ.dbl 121665 S).W = 16 * c ^ 4 * ((1 - y ^ 2) * (1 + 121665 * (1 - y ^ 2))) := by
    simp only [XZ.dbl, hU, hW]; ring
  rw [IsU, eU, eW]
  constructor
  · by_cases hy : y = 0
    · right
      subst hy
      rw [show (16 : F) * c ^ 4 * ((1 - 0 ^ 2) * (1 + 121665 * (1 - 0 ^ 2))) = 16 * c ^ 4 * 121666 by ring]
      exact mul_ne_zero (mul_ne_zero h16 (pow_ne_zero 4 hc)) a24_succ_ne
    · exact .inl (mul_ne_zero (mul_ne_zero h16 (pow_ne_zero 4 hc)) (pow_ne_zero 2 hy))
  · change _ * (1 - (y * y + x * x) / (1 - dF * x * x * y * y)) =
      _ * (1 + (y * y + x * x) / (1 - dF * x * x * y * y))
    have key : y ^ 2 = (1 + 121665 * (1 - y ^ 2)) * (1 + x ^ 2) := by
      linear_combination 121666 * hC + y ^ 2 * x ^ 2 * a24_d
    rw [one_sub_div hm, one_add_div hm, mul_div_assoc', mul_div_assoc', div_left_inj₀ hm]
    linear_combination 16 * c ^ 4 * (2 * (1 - y ^ 2)) * key +
      16 * c ^ 4 * (y ^ 2 - (1 - y ^ 2) * (1 + 121665 * (1 - y ^ 2))) * hC

/-- The ladder's differential addition of points whose difference has the
affine coordinate `u ≠ 0` is the group's addition. -/
theorem IsU.add {P Q : Point dF} {S T : XZ F} {u : F} (hu : u ≠ 0)
    (hd : u * (1 - (Q - P).1.2) = 1 + (Q - P).1.2) (hP : IsU P S) (hQ : IsU Q T) :
    IsU (P + Q) (XZ.add S T u) := by
  rw [sub_eq_add_neg Q P, Point.val_add, Point.val_neg] at hd
  obtain ⟨c, hc, hU, hW⟩ := hP.scale
  obtain ⟨e, he, hU', hW'⟩ := hQ.scale
  have h2 := two_ne
  have h16 : (16 : F) ≠ 0 := by
    rw [show (16 : F) = 2 ^ 4 by norm_num]; exact pow_ne_zero 4 h2
  obtain ⟨⟨x1, y1⟩, h1⟩ := P
  obtain ⟨⟨x2, y2⟩, h2'⟩ := Q
  have hm := one_sub_ne_zero h1 h2'
  have hp := one_add_ne_zero h1 h2'
  have c1 : -x1 ^ 2 + y1 ^ 2 = 1 + dF * x1 ^ 2 * y1 ^ 2 := h1
  have c2 : -x2 ^ 2 + y2 ^ 2 = 1 + dF * x2 ^ 2 * y2 ^ 2 := h2'
  dsimp only at hm hp hU hW hU' hW'
  simp only [rind.edwards.add] at hd
  have hp' : 1 - dF * x2 * -x1 * y2 * y1 ≠ 0 := by
    convert hp using 1; ring
  rw [one_sub_div hp', one_add_div hp', mul_div_assoc', div_left_inj₀ hp'] at hd
  have eU : (XZ.add S T u).U = 16 * (c * e) ^ 2 * (y1 + y2) ^ 2 := by
    simp only [XZ.add, hU, hW, hU', hW']; ring
  have eW : (XZ.add S T u).W = 16 * (c * e) ^ 2 * (u * (y1 - y2) ^ 2) := by
    simp only [XZ.add, hU, hW, hU', hW']; ring
  have hk : (16 : F) * (c * e) ^ 2 ≠ 0 := mul_ne_zero h16 (pow_ne_zero 2 (mul_ne_zero hc he))
  -- The difference's `1 - y`, with its denominator multiplied out.
  have hs : 1 + dF * x1 * x2 * y1 * y2 - (y1 * y2 - x1 * x2) ≠ 0 := by
    intro h0
    exact mul_ne_zero h2 hp (by linear_combination (1 + u) * h0 - hd)
  rw [IsU, eU, eW]
  constructor
  · by_contra hn
    push Not at hn
    obtain ⟨n1, n2⟩ := hn
    have s1 := pow_eq_zero_iff (two_ne_zero) |>.mp ((mul_eq_zero.mp n1).resolve_left hk)
    have s2 := pow_eq_zero_iff (two_ne_zero) |>.mp
      ((mul_eq_zero.mp ((mul_eq_zero.mp n2).resolve_left hk)).resolve_left hu)
    have hy1 : y1 = 0 := (mul_eq_zero.mp (show 2 * y1 = 0 by linear_combination s1 + s2)).resolve_left h2
    have hy2 : y2 = 0 := (mul_eq_zero.mp (show 2 * y2 = 0 by linear_combination s1 - s2)).resolve_left h2
    subst hy1 hy2
    have hq : u * (1 + x1 * x2) ^ 2 = 0 := by linear_combination (1 + x1 * x2) * hd + x1 ^ 2 * c2 - c1
    have hq' := pow_eq_zero_iff (two_ne_zero) |>.mp ((mul_eq_zero.mp hq).resolve_left hu)
    exact h2 (by linear_combination (1 + u) * hq' - hd)
  · change _ * (1 - (y1 * y2 + x1 * x2) / (1 - dF * x1 * x2 * y1 * y2)) =
      _ * (1 + (y1 * y2 + x1 * x2) / (1 - dF * x1 * x2 * y1 * y2))
    rw [one_sub_div hm, one_add_div hm, mul_div_assoc', mul_div_assoc', div_left_inj₀ hm]
    refine mul_right_cancel₀ hs ?_
    linear_combination 16 * (c * e) ^ 2 * (4 * y1 * y2) * ((y2 ^ 2 - 1) * c1 + x1 ^ 2 * (1 + dF * y1 ^ 2) * c2) -
      16 * (c * e) ^ 2 * (y1 - y2) ^ 2 * (1 - dF * x1 * x2 * y1 * y2 + (y1 * y2 + x1 * x2)) * hd

/-- The coordinate of `(X : Z)`, for the identity too, whose `(1 + 1) / 0` is
0 as `x_2 * z_2^(p - 2)` is. -/
theorem IsU.toU {P : Point dF} {S : XZ F} (h : IsU P S) : S.toU = (1 + P.1.2) / (1 - P.1.2) := by
  obtain ⟨c, hc, hU, hW⟩ := h.scale
  rw [XZ.toU, hU, hW, mul_div_mul_left _ _ hc]

/-- The ladder's pair holds the u of `m • B` and `(m + 1) • B`, and each step
appends a bit to `m`. -/
theorem isU_loop {B : Point dF} {u : F} (hu : u ≠ 0) (hB : u * (1 - B.1.2) = 1 + B.1.2) (k : Nat) :
    ∀ (t m : Nat) (s : XZ.LadderState F),
      IsU (m • B) (hol.pair s).1 → IsU ((m + 1) • B) (hol.pair s).2 →
      IsU ((m * 2 ^ t + k % 2 ^ t) • B) (hol.pair (XZ.ladderLoop 121665 u k t s)).1
  | 0, m, s, h0, _ => by simpa [XZ.ladderLoop, Nat.mod_one] using h0
  | t + 1, m, s, h0, h1 => by
    rw [XZ.ladderLoop]
    have hsum : IsU ((2 * m + 1) • B) (XZ.add (hol.pair s).1 (hol.pair s).2 u) := by
      have h := h0.add hu (by rwa [succ_nsmul', add_sub_cancel_right]) h1
      rwa [← add_nsmul, show m + (m + 1) = 2 * m + 1 by ring] at h
    have hk : k % 2 ^ (t + 1) = k % 2 ^ t + 2 ^ t * (k.testBit t).toNat := by
      rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (k / 2 ^ t) with h | h <;> simp [h]
    have h := isU_loop hu hB k t (2 * m + (k.testBit t).toNat)
      (XZ.ladderStep 121665 u s (k.testBit t)) ?_ ?_
    · rwa [show (2 * m + (k.testBit t).toNat) * 2 ^ t + k % 2 ^ t = m * 2 ^ (t + 1) + k % 2 ^ (t + 1) by
        rw [hk, pow_succ]; ring] at h
    all_goals rw [hol.pair_ladderStep, hol.step]; cases k.testBit t
    · simpa [two_mul, add_nsmul] using h0.dbl
    · simpa using hsum
    · simpa using hsum
    · have h := h1.dbl
      rwa [← add_nsmul, show m + 1 + (m + 1) = 2 * m + 1 + 1 by ring] at h

/-- RFC 7748's ladder from the u-coordinate of `B` is the u-coordinate of
`B`'s multiple. -/
theorem ladder_nsmul {B : Point dF} {u : F} (hu : u ≠ 0) (hB : u * (1 - B.1.2) = 1 + B.1.2)
    {bits k : Nat} (hk : k < 2 ^ bits) :
    XZ.ladder 121665 bits k u = (1 + (k • B).1.2) / (1 - (k • B).1.2) := by
  have h := isU_loop hu hB k bits 0 ⟨⟨1, 0⟩, ⟨u, 1⟩, false⟩
    (by simp [IsU, hol.pair, XZ.cswap]) (by simp [IsU, hol.pair, XZ.cswap, hB])
  rw [zero_mul, zero_add, Nat.mod_eq_of_lt hk] at h
  exact h.toU

/-- X25519 of the base point 9 is edwards25519's fixed-base multiple, mapped by
RFC 7748 §4.1's `u = (1 + y) / (1 - y)`. -/
theorem rfcx25519_base (k : Nat) :
    let y := (montgomery.clamp k • toPoint edB edOnCurve_B).1.2
    rfcx25519 k 9 = ((1 + y) / (1 - y)).val := by
  dsimp only
  have hB : (9 : F) * (1 - (toPoint edB edOnCurve_B).1.2) = 1 + (toPoint edB edOnCurve_B).1.2 := by
    simp only [toPoint, edB]
    decide +kernel
  rw [rfcx25519_eq_ladder, ← ladder_nsmul (by decide +kernel) hB (montgomery.clamp_lt k)]
  norm_num

end rind.spec
