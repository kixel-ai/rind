module
public import Rind.X86_64.RsazSqrBlocks
@[expose] public section

open rind.x86_64.rsaz Finset

namespace rind.x86_64.rsaz_sqr

/-!
# The arithmetic of RSAZ's separate reduction loop

Only the low half of the square enters the nine iterations. The high
half stays on the stack until the final vector adds. The split need not
be normalized: each column may still have carries for the next one.
-/

/-- Removing `i` digits adds a multiple of the modulus with an `i`-digit multiplier. -/
def Reduced (m i x y : Nat) : Prop :=
  ∃ q, q < 2 ^ (29 * i) ∧ y * 2 ^ (29 * i) = x + m * q

/-- Join adjacent groups of digits, keeping the earlier multiplier in
the low positions. -/
theorem Reduced.append {m i j x y z : Nat} (a : Reduced m i x y) (b : Reduced m j y z) :
    Reduced m (i + j) x z := by
  obtain ⟨q, hq, ha⟩ := a
  obtain ⟨r, hr, hb⟩ := b
  refine ⟨q + r * 2 ^ (29 * i), ?_, ?_⟩
  · rw [Nat.mul_add, Nat.add_comm (29 * i), pow_add]
    calc
      _ < 2 ^ (29 * i) + r * 2 ^ (29 * i) := Nat.add_lt_add_right hq _
      _ = (r + 1) * 2 ^ (29 * i) := by rw [Nat.succ_mul r, Nat.add_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ hr
  · rw [Nat.mul_add, Nat.add_comm (29 * i), pow_add, ← Nat.mul_assoc, hb, Nat.add_mul, ha]
    ring

set_option exponentiation.threshold 1044 in
/-- After the loop removes 36 digits, adding the untouched high half gives
the almost Montgomery square before the final two passes of carries. -/
theorem reduce_square (w : Nat → BitVec 64)
    (hw : ∀ k < 36, (w (8 * k)).toNat ≤ 671088640)
    (m high A0 A9 : Nat)
    (split : A0 + high * 2 ^ 1044 = ∑ i ∈ range 4, pass w i 9)
    (red : Reduced m 36 A0 A9) :
    ∃ q, q < 2 ^ 1044 ∧ (A9 + high) * 2 ^ 1044 = limbs w 36 ^ 2 + m * q := by
  obtain ⟨q, hq, he⟩ := red
  change A9 * 2 ^ 1044 = _ at he
  refine ⟨q, hq, ?_⟩
  rw [Nat.add_mul, he, ← square w hw, ← split]
  exact Nat.add_right_comm _ _ _

end rind.x86_64.rsaz_sqr

/-- info: 'rind.x86_64.rsaz_sqr.reduce_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.rsaz_sqr.reduce_square
