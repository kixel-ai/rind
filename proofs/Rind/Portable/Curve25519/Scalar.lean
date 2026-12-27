module
public import Rind.Portable.Curve25519.Mont
public import Rind.Portable.Curve25519.Decode
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# `low::portable::curve25519`'s scalars

Reduction and `x * y + c` modulo the group's order. Each splits its operand at
bit 252, below the order, and folds the upper part by `2^252 * 2^256`, whose
second factor Montgomery's product cancels.
-/

namespace rind.portable.edwards
open rind.portable.low.portable.curve25519 rind.portable.edwards.low.portable.curve25519

/-- 2²⁵⁶ cancels modulo the order. -/
theorem cancel_R {a b : Nat} (h : 2 ^ 256 * a % n25519 = 2 ^ 256 * b % n25519) : a % n25519 = b % n25519 :=
  Nat.ModEq.cancel_left_of_coprime (c := 2 ^ 256) (by decide +kernel) h

@[step]
theorem mont_add_spec (x y : Mont) (hx : montNat x < n25519) (hy : montNat y < n25519) :
    mont_add x y ⦃ r => montNat r < n25519 ∧ montNat r = (montNat x + montNat y) % n25519 ⦄ := by
  unfold mont_add
  step as ⟨r, hr⟩
  exact ⟨hr ▸ Nat.mod_lt _ (by decide), hr⟩

theorem mont_mul_spec (x y : Mont) (a : Nat) (hx : montNat x < n25519) (hy : montNat y < n25519)
    (ha : montNat y = 2 ^ 256 * a % n25519) :
    mont_mul x y ⦃ r => montNat r < n25519 ∧ montNat r = montNat x * a % n25519 ⦄ := by
  unfold mont_mul
  step as ⟨r, hr, h⟩
  refine ⟨hr, ?_⟩
  rw [← Nat.mod_eq_of_lt hr]
  apply cancel_R
  rw [h, ha, Nat.mul_mod_mod]
  ring_nf

theorem mont_mul_spec' (x y : Mont) (a : Nat) (hx : montNat x < n25519) (hy : montNat y < n25519)
    (ha : montNat x = 2 ^ 256 * a % n25519) :
    mont_mul x y ⦃ r => montNat r < n25519 ∧ montNat r = a * montNat y % n25519 ⦄ := by
  unfold mont_mul
  step as ⟨r, hr, h⟩
  refine ⟨hr, ?_⟩
  rw [← Nat.mod_eq_of_lt hr]
  apply cancel_R
  rw [h, ha, Nat.mod_mul_mod]
  ring_nf

theorem r_2_252 : wordsNat tables.R_2_252.val = 2 ^ 256 * 2 ^ 252 % n25519 := by
  unfold tables.R_2_252
  decide +kernel

theorem r2 : wordsNat tables.R2.val = 2 ^ 256 * 2 ^ 256 % n25519 := by
  unfold tables.R2
  decide +kernel

theorem lt_order {a : Nat} (h : a < 2 ^ 252) : a < n25519 := h.trans (by decide)

/-- The low 60 bits of a word. -/
theorem and_mask60 (x : U64) : x.val &&& U64.rMax >>> 4 = x.val % 2 ^ 60 := by
  rw [show U64.rMax >>> 4 = 2 ^ 60 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

/-- Two words' bits from bit 60 of the first. -/
theorem join60 (a b : U64) : a.val >>> 60 ||| b.val <<< 4 % U64.size = a.val / 2 ^ 60 + 16 * (b.val % 2 ^ 60) := by
  have ha := a.hBounds
  have hb := b.hBounds
  simp only [UScalarTy.numBits] at ha hb
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits],
    show b.val * 2 ^ 4 % 2 ^ 64 = 2 ^ 4 * (b.val % 2 ^ 60) by omega, Nat.or_comm,
    ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  omega

@[step]
theorem reduce4_spec (x : Std.Array U64 4#usize) :
    reduce4 x ⦃ r => montNat r < n25519 ∧ montNat r = wordsNat x.val % n25519 ⦄ := by
  have hl : x.val.length = 4 := x.property
  unfold reduce4
  step as ⟨x0, h0⟩
  step as ⟨x1, h1⟩
  step as ⟨x2, h2⟩
  step as ⟨x3, h3⟩
  step as ⟨m, hm⟩
  step as ⟨lo, hlo⟩
  step as ⟨hi, hhi⟩
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨r, hr⟩
  have e := wordsNat_four x.val hl
  rw [getElem!_pos x.val 0 (by omega), getElem!_pos x.val 1 (by omega), getElem!_pos x.val 2 (by omega),
    getElem!_pos x.val 3 (by omega), ← h0, ← h1, ← h2, ← h3] at e
  have b0 := x0.hBounds
  have b1 := x1.hBounds
  have b2 := x2.hBounds
  have b3 := x3.hBounds
  simp only [UScalarTy.numBits] at b0 b1 b2 b3
  rw [UScalar.val_and, hm, and_mask60] at hlo
  rw [Nat.shiftRight_eq_div_pow] at hhi
  change montNat a = wordsNat [x0, x1, x2, lo] at ha
  change montNat b = wordsNat [hi, 0#u64, 0#u64, 0#u64] at hb
  rw [wordsNat_four _ rfl] at ha hb
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, UScalar.ofNatCore_val_eq, hlo, hhi] at ha hb
  rw [r_2_252] at hr
  step with mont_mul_spec b r (2 ^ 252) (lt_order (by omega)) (hr ▸ Nat.mod_lt _ (by decide)) hr as ⟨c, hc, ec⟩
  step with mont_add_spec a c (lt_order (by omega)) hc as ⟨s, hs, es⟩
  refine ⟨hs, ?_⟩
  rw [es, ec, Nat.add_mod_mod, e]
  congr 1
  omega

@[step]
theorem bignum_madd_n25519_spec (z x y c : Std.Array U64 4#usize) :
    bignum_madd_n25519 z x y c ⦃ r =>
      wordsNat r.val = (wordsNat x.val * wordsNat y.val + wordsNat c.val) % n25519 ⦄ := by
  unfold bignum_madd_n25519
  step as ⟨a, ha, ea⟩
  step as ⟨r, hr⟩
  rw [r2] at hr
  step with mont_mul_spec a r (2 ^ 256) ha (hr ▸ Nat.mod_lt _ (by decide)) hr as ⟨x1, hx1, ex1⟩
  step as ⟨b, hb, eb⟩
  step with mont_mul_spec' x1 b (montNat a) hx1 hb (by rw [ex1, mul_comm]) as ⟨p, hp, ep⟩
  step as ⟨d, hd, ed⟩
  step as ⟨s, hs, es⟩
  step as ⟨w, hw⟩
  rw [hw, es, ep, ed, ea, eb, Nat.add_mod_mod, Nat.mod_add_mod]
  exact Nat.ModEq.add_right _ ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _))

@[step]
theorem bignum_mod_n25519_spec (z : Std.Array U64 4#usize) (x : Std.Array U64 8#usize) :
    bignum_mod_n25519 z x ⦃ r => wordsNat r.val = wordsNat x.val % n25519 ⦄ := by
  have hl : x.val.length = 8 := x.property
  have e : wordsNat x.val = x.val[0]!.val + 2 ^ 64 * (x.val[1]!.val + 2 ^ 64 * (x.val[2]!.val + 2 ^ 64 *
      (x.val[3]!.val + 2 ^ 64 * (x.val[4]!.val + 2 ^ 64 * (x.val[5]!.val + 2 ^ 64 * (x.val[6]!.val + 2 ^ 64 *
        x.val[7]!.val)))))) := by
    match h : x.val, hl with
    | [a, b, c, d, e, f, g, h], _ => simp [wordsNat, Nat.ofDigits]
  unfold bignum_mod_n25519
  step as ⟨x0, h0⟩
  step as ⟨x1, h1⟩
  step as ⟨x2, h2⟩
  step as ⟨x3, h3⟩
  step as ⟨m, hm⟩
  step as ⟨l3, hl3⟩
  step as ⟨a0, ha0⟩
  step as ⟨x4, h4⟩
  step as ⟨b0, hb0⟩
  step as ⟨c0, hc0⟩
  step as ⟨a1, ha1⟩
  step as ⟨x5, h5⟩
  step as ⟨b1, hb1⟩
  step as ⟨c1, hc1⟩
  step as ⟨a2, ha2⟩
  step as ⟨x6, h6⟩
  step as ⟨b2, hb2⟩
  step as ⟨c2, hc2⟩
  step as ⟨a3, ha3⟩
  step as ⟨x7, h7⟩
  step as ⟨b3, hb3⟩
  step as ⟨c3, hc3⟩
  step as ⟨d3, hd3⟩
  step as ⟨top, htop⟩
  step as ⟨r, hr⟩
  step as ⟨lo, elo⟩
  step as ⟨mid, emid⟩
  step as ⟨hi, ehi⟩
  rw [getElem!_pos x.val 0 (by omega), getElem!_pos x.val 1 (by omega), getElem!_pos x.val 2 (by omega),
    getElem!_pos x.val 3 (by omega), getElem!_pos x.val 4 (by omega), getElem!_pos x.val 5 (by omega),
    getElem!_pos x.val 6 (by omega), getElem!_pos x.val 7 (by omega), ← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6,
    ← h7] at e
  rw [UScalar.val_and, hm, and_mask60] at hl3 hd3
  rw [UScalar.val_or, ha0, hb0, join60] at hc0
  rw [UScalar.val_or, ha1, hb1, join60] at hc1
  rw [UScalar.val_or, ha2, hb2, join60] at hc2
  rw [UScalar.val_or, ha3, hb3, join60] at hc3
  rw [Nat.shiftRight_eq_div_pow] at htop
  change montNat lo = wordsNat [x0, x1, x2, l3] at elo
  change montNat mid = wordsNat [c0, c1, c2, d3] at emid
  change montNat hi = wordsNat [top, 0#u64, 0#u64, 0#u64] at ehi
  rw [wordsNat_four _ rfl] at elo emid ehi
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, UScalar.ofNatCore_val_eq] at elo emid ehi
  have b0' := x0.hBounds
  have b1' := x1.hBounds
  have b2' := x2.hBounds
  have b3' := x3.hBounds
  have b4' := x4.hBounds
  have b5' := x5.hBounds
  have b6' := x6.hBounds
  have b7' := x7.hBounds
  simp only [UScalarTy.numBits] at b0' b1' b2' b3' b4' b5' b6' b7'
  clear hm ha0 hb0 ha1 hb1 ha2 hb2 ha3 hb3
  rw [r_2_252] at hr
  have hrl : montNat r < n25519 := hr ▸ Nat.mod_lt _ (by decide)
  have hsplit : montNat lo + (montNat mid + montNat hi * 2 ^ 252) * 2 ^ 252 = wordsNat x.val := by omega
  step with mont_mul_spec hi r (2 ^ 252) (lt_order (by omega)) hrl hr as ⟨p, hp, ep⟩
  step with mont_add_spec mid p (lt_order (by omega)) hp as ⟨s, hs, es⟩
  step with mont_mul_spec s r (2 ^ 252) hs hrl hr as ⟨q, hq, eq⟩
  step with mont_add_spec lo q (lt_order (by omega)) hq as ⟨t, ht, et⟩
  step as ⟨w, hw⟩
  rw [hw, et, eq, es, ep, Nat.add_mod_mod, ← hsplit]
  exact Nat.ModEq.add_left _ (Nat.ModEq.mul_right _ ((Nat.mod_modEq _ _).trans (Nat.ModEq.add_left _ (Nat.mod_modEq _ _))))

end rind.portable.edwards
