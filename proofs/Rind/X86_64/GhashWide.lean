module
public import Rind.Gf128
@[expose] public section

/-!
# Carry-less multiplication with 64-bit integer products

Each mask selects one bit per nibble. Clearing the bottom nibble of the
first operand leaves at most 15 partial products. At every retained bit i,
even 15 copies of the output mask below i sum to less than 2^i. Hence
integer addition and XOR agree at i. Check these bounds and the alignment
of the shifted masks on the constants alone.
-/

open rind.vale rind.simd

namespace rind.x86_64.wide

private def count (mask : BitVec 64) : ℕ → ℕ
  | 0 => 0
  | k + 1 => count mask k + (mask.getLsbD k).toNat

private theorem parity (a b i : ℕ) (h : a % 2^i + b % 2^i < 2^i) :
    (a + b).testBit i = (a.testBit i ^^ b.testBit i) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div (by omega : 0 < 2^i), ite_eq_right (by omega)]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (a / 2^i) with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one (b / 2^i) with hb | hb <;>
    simp [ha, hb, Nat.add_mod]

private theorem product (a b ma mb : BitVec 64) (m : BitVec 128)
    (hc : count ma 64 ≤ 15)
    (halign : ∀ j : Fin 64, ma.getLsbD j → (mb.setWidth 128 <<< j.val) &&& m = mb.setWidth 128 <<< j.val)
    (hspace : ∀ i : Fin 128, m.getLsbD i → 15 * (m.toNat % 2^i.val) < 2^i.val) :
    toPoly (((a &&& ma).setWidth 128 * (b &&& mb).setWidth 128) &&& m) =
      toPoly (a &&& ma) * toPoly (b &&& mb) := by
  set x := a &&& ma
  set y := b &&& mb
  rw [mul_comm (toPoly x), ← toPoly_clmul]
  congr 1
  have aux (k : ℕ) (hk : k ≤ 64) (hn : count ma k ≤ 15) :
      let p := x.toNat % 2^k * y.toNat
      (∀ i : Fin 128, m.getLsbD i → p % 2^i.val ≤ count ma k * (m.toNat % 2^i.val)) ∧
      BitVec.ofNat 128 p &&& m = clmulAux y x k := by
    induction k with
    | zero => simp [clmulAux, count, Nat.mod_one]
    | succ k ih =>
      rw [count] at hn
      obtain ⟨bound, eq⟩ := ih (by omega) (by omega)
      dsimp only at bound eq ⊢
      rw [Nat.mod_pow_succ, ← Nat.toNat_testBit, BitVec.testBit_toNat, clmulAux, count]
      by_cases hx : x.getLsbD k
      · have hm : ma.getLsbD k = true := by
          rw [show x = a &&& ma from rfl, BitVec.getLsbD_and] at hx
          exact (Bool.and_eq_true_iff.mp hx).2
        simp only [hx, hm, Bool.toNat_true, mul_one, add_mul, ite_true] at hn ⊢
        have aligned : (y.setWidth 128 <<< k) &&& m = y.setWidth 128 <<< k := by
          rw [show y = b &&& mb from rfl, BitVec.setWidth_and, BitVec.shiftLeft_and_distrib, BitVec.and_assoc,
            halign ⟨k, by omega⟩ hm]
        have shift : BitVec.ofNat 128 (2^k * y.toNat) = y.setWidth 128 <<< k := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq,
            Nat.mod_eq_of_lt (show y.toNat < 2^128 from lt_trans y.isLt (by decide)), mul_comm]
        have small (i : Fin 128) :
            (2^k * y.toNat) % 2^i.val ≤ m.toNat % 2^i.val := by
          rw [← Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 i.isLt.le), ← BitVec.toNat_ofNat (w := 128), shift, ← aligned,
            BitVec.toNat_and, Nat.and_mod_two_pow]
          exact Nat.and_le_right
        constructor
        · intro i hi
          rw [Nat.add_mod, one_mul]
          exact le_trans (Nat.mod_le _ _) (Nat.add_le_add (bound i hi) (small i))
        · apply BitVec.eq_of_getLsbD_eq
          intro i hi
          rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, ← eq, ← shift, BitVec.getLsbD_and]
          by_cases h : m.getLsbD i
          · have hlt := lt_of_le_of_lt (Nat.mul_le_mul_right _ hn) (hspace ⟨i, hi⟩ h)
            rw [add_mul, one_mul] at hlt
            simp only [h, Bool.and_true, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
            exact parity _ _ i (lt_of_le_of_lt (Nat.add_le_add (bound ⟨i, hi⟩ h) (small ⟨i, hi⟩)) hlt)
          · rw [shift, ← aligned, BitVec.getLsbD_and]
            simp [h]
      · simp only [hx, Bool.toNat_false, mul_zero, add_zero, Bool.false_eq_true, ite_false]
        rw [show clmulAux y x k ^^^ 0 = clmulAux y x k from BitVec.xor_zero]
        exact ⟨fun i hi => le_trans (bound i hi) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)), eq⟩
  have e := (aux 64 le_rfl hc).2
  rw [Nat.mod_eq_of_lt x.isLt] at e
  unfold clmul
  rw [← e]
  rfl

/-- Contributions from the four bits omitted by the spaced products. -/
def extra (a b : BitVec 64) : BitVec 128 :=
  ((0#64 - (a &&& 1)) &&& b).setWidth 128 ^^^
    ((0#64 - (a >>> 1 &&& 1)) &&& b).setWidth 128 <<< 1 ^^^
    ((0#64 - (a >>> 2 &&& 1)) &&& b).setWidth 128 <<< 2 ^^^
    ((0#64 - (a >>> 3 &&& 1)) &&& b).setWidth 128 <<< 3

private theorem extra_eq (a b : BitVec 64) :
    toPoly (extra a b) = toPoly (a &&& 15) * toPoly b := by
  rw [mul_comm, ← toPoly_clmul]
  congr 1
  simp only [extra, clmul, clmulAux]
  bv_decide

/-- The four masked sums of products and the bottom nibble. -/
def mul (a b : BitVec 64) : BitVec 128 :=
  let m := fun x y : BitVec 64 => x.setWidth 128 * y.setWidth 128
  let a0 := a &&& 0x1111111111111110#64
  let a1 := a &&& 0x2222222222222220#64
  let a2 := a &&& 0x4444444444444440#64
  let a3 := a &&& 0x8888888888888880#64
  let b0 := b &&& 0x1111111111111111#64
  let b1 := b &&& 0x2222222222222222#64
  let b2 := b &&& 0x4444444444444444#64
  let b3 := b &&& 0x8888888888888888#64
  let c0 := m a0 b0 ^^^ m a1 b3 ^^^ m a2 b2 ^^^ m a3 b1
  let c1 := m a0 b1 ^^^ m a1 b0 ^^^ m a2 b3 ^^^ m a3 b2
  let c2 := m a0 b2 ^^^ m a1 b1 ^^^ m a2 b0 ^^^ m a3 b3
  let c3 := m a0 b3 ^^^ m a1 b2 ^^^ m a2 b1 ^^^ m a3 b0
  (c0 &&& 0x11111111111111111111111111111111#128) ^^^ (c1 &&& 0x22222222222222222222222222222222#128) ^^^
    (c2 &&& 0x44444444444444444444444444444444#128) ^^^ (c3 &&& 0x88888888888888888888888888888888#128) ^^^ extra a b

private theorem distribute (a b m : BitVec 128) :
    (a ^^^ b) &&& m = (a &&& m) ^^^ (b &&& m) := by bv_decide

set_option maxHeartbeats 2000000 in
/-- The masked integer products compute polynomial multiplication in GF(2). -/
theorem mul_spec (a b : BitVec 64) : toPoly (mul a b) = toPoly a * toPoly b := by
  have ha : (a &&& 0x1111111111111110#64) ^^^ (a &&& 0x2222222222222220#64) ^^^
      (a &&& 0x4444444444444440#64) ^^^ (a &&& 0x8888888888888880#64) ^^^ (a &&& 15) = a := by bv_decide
  have hb : (b &&& 0x1111111111111111#64) ^^^ (b &&& 0x2222222222222222#64) ^^^
      (b &&& 0x4444444444444444#64) ^^^ (b &&& 0x8888888888888888#64) = b := by bv_decide
  simp (disch := decide +kernel) only [mul, distribute, toPoly_xor, product, extra_eq]
  have hb' := congrArg toPoly hb
  simp only [toPoly_xor] at hb'
  rw [← hb']
  conv => rhs; rw [← ha]; simp only [toPoly_xor]
  ring

end rind.x86_64.wide
