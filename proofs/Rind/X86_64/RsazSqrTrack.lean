module
public import Rind.X86_64.RsazSqrIter
public import Rind.X86_64.RsazSqrColumn
@[expose] public section

/-!
# Column 31 through the reduction loop

Iteration 7's capped sum is column 31's: its interval bound overshoots
`2^64`, so `cap7` bounds it by `column31_lt` instead. That needs column
31's value split into the products of `a₀`, the first digit `q₀` and the
modulus's lowest limb, so the loop tracks the column's slot: window lane
`27 - 4j` at iteration `j`'s head, then `r12` at the eighth. Each
iteration adds four digit products, the seventh a fifth, each at most
`M² = (2^29 - 1)²`; the first's pending digit is `q₀`.
-/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz

namespace rind.x86_64.rsaz_sqr

namespace E

theorem add_le {a b : E} {A B : Nat} (ha : a.nat ≤ A) (hb : b.nat ≤ B) : (E.add a b).nat ≤ A + B :=
  Nat.add_le_add ha hb

theorem mul_le {a b : E} {A B : Nat} (ha : a.nat ≤ A) (hb : b.nat ≤ B) : (E.mul a b).nat ≤ A * B :=
  Nat.mul_le_mul ha hb

theorem mul32_le {a b : E} {A B : Nat} (ha : a.nat ≤ A) (hb : b.nat ≤ B) : (E.mul32 a b).nat ≤ A * B :=
  Nat.mul_le_mul ha hb

theorem q_le (a : E) (k : BitVec 64) : (E.q a k).nat ≤ 536870911 := by
  have := Nat.mod_lt (a.nat * k.toNat) (show 0 < 2 ^ 29 by norm_num)
  simp only [E.nat]; omega

theorem shr_le {a : E} {A : Nat} (ha : a.nat ≤ A) : (E.shr a).nat ≤ A / 2 ^ 29 := Nat.div_le_div_right ha

theorem leaf_nat (x : BitVec 64) (b : Nat) : (E.leaf x b).nat = x.toNat := rfl

end E

/-- The modulus's limbs, all at most `M`: below 36 by the contract, zero from 36. -/
def Limbs (nw : Nat → BitVec 64) : Prop := ∀ c, c % 8 = 0 → c < 320 → (nw c).toNat ≤ 536870911

theorem Limbs.leaf {nw : Nat → BitVec 64} (h : Limbs nw) (c b : Nat) (h8 : c % 8 = 0) (hc : c < 320) :
    (E.leaf (nw c) b).nat ≤ 536870911 := h c h8 hc

set_option hygiene false in
/-- A sum of a leaf and digit products, bounded leaf by leaf, each limb by `M` and each digit by `M`. -/
macro "slot_le" : tactic => `(tactic| repeat' (first
  | apply E.add_le | apply E.mul32_le | apply E.mul_le | apply E.shr_le | exact E.q_le _ _
  | (apply hN.leaf <;> decide) | exact le_refl _))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- A window lane below 28 leaves the lane four above plus four digit products, the pending digit's first. -/
theorem lane_out (Y : XReg → Nat → BitVec 64) (nw : Nat → BitVec 64) (x10 x11 x12 k : BitVec 64)
    (b : Nat → Nat) (hN : Limbs nw) (o : Nat) (ho : o < 28) :
    E.nat (bodyE Y nw x10 x11 x12 k b o) ≤
      (Y (vreg ((o + 4) / 4 + 1)) ((o + 4) % 4)).toNat + (Y .xmm12 0).toNat * 536870911 +
        3 * (536870911 * 536870911) := by
  interval_cases o
  all_goals
    refine le_trans (show E.nat (bodyE Y nw x10 x11 x12 k b _) ≤ _ by simp only [bodyE]; slot_le) ?_
    simp only [E.leaf_nat, vreg, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod]
    omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- `r12` leaves lane 3 plus five digit products, the pending digit's first. -/
theorem r12_out (Y : XReg → Nat → BitVec 64) (nw : Nat → BitVec 64) (x10 x11 x12 k : BitVec 64)
    (b : Nat → Nat) (hN : Limbs nw) :
    E.nat (bodyE Y nw x10 x11 x12 k b 40) ≤
      (Y .xmm1 3).toNat + (Y .xmm12 0).toNat * 536870911 + 4 * (536870911 * 536870911) := by
  refine le_trans (show E.nat (bodyE Y nw x10 x11 x12 k b 40) ≤ _ by simp only [bodyE]; slot_le) ?_
  simp only [E.leaf_nat]
  omega

theorem cap7_fits : (capX (fun _ _ => 0) (fun _ => 0) 0 0 0 0 (rb 7)).fits = true := by decide +kernel

set_option maxHeartbeats 4000000 in
/-- Iteration 7's capped sum, column 31's, does not wrap: its slot holds column 31 of the square, at most
`2 a₀ B + 30 B²` with `B = 2^29 + 63`, plus `q₀`'s and 28 other digit products; with the two digit products
and the carry iteration 7 adds and its own digit's product, that is below `2^64` by `column31_lt`. -/
theorem cap7 (Y : XReg → Nat → BitVec 64) (nw : Nat → BitVec 64) (x10 x11 x12 k : BitVec 64) (hN : Limbs nw)
    (h10 : x10.toNat ≤ rb 7 33) (h11 : x11.toNat ≤ rb 7 34) (ok : E.ok (capE Y nw x10 x11 x12 k (rb 7)))
    (a0 q0 Z : Nat) (ha0 : a0 ≤ 536870975) (hq0 : q0 ≤ 536870911)
    (hZ : Z ≤ 2 * (a0 * 536870975) + 30 * (536870975 * 536870975))
    (hmod : (a0 * a0 + q0 * (nw 0).toNat) % 2 ^ 29 = 0)
    (h12 : x12.toNat ≤ Z + q0 * 536870911 + 28 * (536870911 * 536870911)) :
    (E.bv (capE Y nw x10 x11 x12 k (rb 7))).toNat = E.nat (capE Y nw x10 x11 x12 k (rb 7)) := by
  obtain ⟨okX, okP⟩ := ok
  have fX : (capX Y nw x10 x11 x12 k (rb 7)).fits = true := by
    rw [← E.shape_fits, capX_shape, E.shape_fits]; exact cap7_fits
  have eX := E.toNat_bv _ okX fX
  have fP : (E.mul (.q (capX Y nw x10 x11 x12 k (rb 7)) k) (.leaf (nw 0) (rb 7 36))).fits = true := by
    show ((capX Y nw x10 x11 x12 k (rb 7)).fits && true && decide (536870911 * rb 7 36 < 18446744073709551616)) = true
    rw [fX]; decide
  have eP := E.toNat_bv _ okP fP
  have hX := (show E.nat (capX Y nw x10 x11 x12 k (rb 7)) ≤ _ by simp only [capX]; slot_le)
  have hq := E.q_le (capX Y nw x10 x11 x12 k (rb 7)) k
  have hc := column31_lt a0 536870975 q0 (E.q (capX Y nw x10 x11 x12 k (rb 7)) k).nat (nw 0).toNat 536870911
    (30 * (536870975 * 536870975) + 30 * (536870911 * 536870911))
    ((x11.toNat + 536870911 * 536870911 + (x10.toNat + 536870911 * 536870911) / 2 ^ 29 +
      536870911 * 536870911) / 2 ^ 29)
    ha0 le_rfl hq0 hq (hN 0 (by decide) (by decide)) le_rfl le_rfl
    (by simp only [rb, headBounds] at h10 h11; norm_num at h10 h11 ⊢; omega) hmod
  show (E.bv (capX Y nw x10 x11 x12 k (rb 7)) + E.bv (E.mul _ _)).toNat =
    E.nat (capX Y nw x10 x11 x12 k (rb 7)) + (E.q (capX Y nw x10 x11 x12 k (rb 7)) k).nat * (nw 0).toNat
  rw [BitVec.toNat_add, eX, eP]
  apply Nat.mod_eq_of_lt
  show _ + (E.q (capX Y nw x10 x11 x12 k (rb 7)) k).nat * (nw 0).toNat < _
  simp only [E.leaf_nat] at hX
  omega

end rind.x86_64.rsaz_sqr

/-- info: 'rind.x86_64.rsaz_sqr.cap7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.rsaz_sqr.cap7

/-- info: 'rind.x86_64.rsaz_sqr.lane_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.rsaz_sqr.lane_out
