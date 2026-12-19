module
public import Rind.Mcu.Rsa.Funs
public import Rind.ArrayFromFn
public import Rind.RsaLemmas
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa rind.mcu.rsa

/-!
# The MCU's 32-bit limbs

What `Rind.Mcu.Mont`, which `admin/limb32-proof` writes from
`Rind.Portable.Mont`, takes over 32-bit limbs where the 64-bit proof takes
`Rind.Portable.Bignum`'s and `Rind.RsaLemmas`'s over 64-bit ones: the number
`words32Nat` reads from a list of limbs, and the borrow of a limb's
subtraction, which a target without 64-bit pointers takes from the operands'
top bits.
-/

namespace rind.mcu

theorem u32_size : U32.size = 2 ^ 32 := by
  simp [U32.size, U32.numBits]

/-! ## Lists of limbs -/

theorem words32Nat_lt' (w : List U32) : words32Nat w < 2 ^ (32 * w.length) := by
  unfold words32Nat
  have := Nat.ofDigits_lt_base_pow_length (b := 2 ^ 32) (l := w.map (·.val)) (by norm_num)
    (fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact y.hBounds)
  simpa [pow_mul] using this

theorem words32Nat_append (a b : List U32) :
    words32Nat (a ++ b) = words32Nat a + 2 ^ (32 * a.length) * words32Nat b := by
  simp only [words32Nat, List.map_append, Nat.ofDigits_append, List.length_map, pow_mul]

theorem words32Nat_cons (x : U32) (l : List U32) :
    words32Nat (x :: l) = x.val + 2 ^ 32 * words32Nat l := by
  simp [words32Nat, Nat.ofDigits_cons]

theorem words32Nat_nil : words32Nat [] = 0 := rfl

theorem words32Nat_replicate_zero (n : Nat) : words32Nat (List.replicate n 0#u32) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, words32Nat_cons, ih]; simp

theorem words32Nat_take_drop (l : List U32) (i : Nat) :
    words32Nat l = words32Nat (l.take i) + 2 ^ (32 * (l.take i).length) * words32Nat (l.drop i) := by
  rw [← words32Nat_append, List.take_append_drop]

theorem words32Nat_take_mod (l : List U32) (k : Nat) :
    words32Nat (l.take k) = words32Nat l % 2 ^ (32 * k) := by
  have h := words32Nat_take_drop l k
  by_cases hk : k ≤ l.length
  · have hlen : (l.take k).length = k := by simp [hk]
    rw [hlen] at h
    have hlt := words32Nat_lt' (l.take k)
    rw [hlen] at hlt
    rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · have ht : l.take k = l := List.take_of_length_le (by omega)
    have hlt := words32Nat_lt' l
    rw [ht, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem words32Nat_take_succ' (l : List U32) (i : Nat) (hi : i < l.length) :
    words32Nat (l.take (i + 1)) = words32Nat (l.take i) + 2 ^ (32 * i) * l[i]!.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, words32Nat_append,
    words32Nat_cons, words32Nat_nil, List.length_take, getElem!_pos l i hi, Nat.min_eq_left hi.le]
  ring

/-- A borrow chain's invariant after `i` limbs, as `sub_chain_step` states it
for 64-bit ones. -/
theorem sub_chain_step32 {X Y D : Int} {bw b : Nat} {xi yi d : Int} (i : Nat)
    (hinv : D - 2 ^ (32 * i) * (bw : Int) = X - Y)
    (hstep : xi - yi - bw = d - 2 ^ 32 * (b : Int)) :
    D + 2 ^ (32 * i) * d - 2 ^ (32 * (i + 1)) * (b : Int) = (X + 2 ^ (32 * i) * xi) - (Y + 2 ^ (32 * i) * yi) := by
  rw [show 32 * (i + 1) = 32 * i + 32 by ring, pow_add]
  linear_combination hinv - (2 ^ (32 * i) : Int) * hstep

/-! ## A limb's borrow -/

/-- A shift by 31 extracts the most significant bit of a limb. -/
private theorem top_bit (x : BitVec 32) : x >>> (31 : Nat) = if x.msb then 1#32 else 0#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.msb_eq_decide]
  have := x.isLt
  split <;> simp_all only [BitVec.toNat_ofNat, decide_eq_true_eq, not_le] <;> omega

private theorem borrow_bit (x y b : BitVec 32) (hb : b ≤ 1#32) :
    (((~~~x &&& y) ||| (~~~(x ^^^ y) &&& (x - y - b))) >>> (31 : Nat)) =
      if x < y ∨ (x = y ∧ b = 1#32) then 1#32 else 0#32 := by
  rw [top_bit, BitVec.msb_or, BitVec.msb_and, BitVec.msb_and, BitVec.msb_not,
    BitVec.msb_not, BitVec.msb_xor]
  have xor_false (a b : Bool) : (a ^^ b) = false ↔ a = b := by cases a <;> cases b <;> decide
  have hx := x.isLt
  have hy := y.isLt
  simp only [BitVec.le_def, BitVec.lt_def, BitVec.toNat_eq, BitVec.msb_eq_decide,
    BitVec.toNat_sub, BitVec.toNat_ofNat, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', xor_false, decide_eq_decide, decide_eq_true_eq,
    decide_eq_false_iff_not] at hb ⊢
  split_ifs <;> first | rfl | omega

/-- `mont::sub_borrow` without 64-bit pointers: the borrow from the top bits
of the operands and the difference, which accounts for one radix. -/
@[step]
theorem mont_sub_borrow_spec (x y b : U32) (hb : b.val ≤ 1) :
    low.generic.limb32.mont.sub_borrow x y b ⦃ r =>
      r.2.val ≤ 1 ∧ (x.val : Int) - y.val - b.val = r.1.val - 2 ^ 32 * r.2.val ⦄ := by
  simp only [low.generic.limb32.mont.sub_borrow, lift, bind_ok, low.ct.opaque,
    U32.Insts.RindLowCtOpaque.opaque, low.ct.opaque_u32]
  rw [show core.num.U32.BITS - 1#u32 = ok 31#u32 from rfl, bind_ok]
  step as ⟨hi, _, hhi⟩
  have hh : hi.bv = if x.bv < y.bv ∨ (x.bv = y.bv ∧ b.bv = 1#32) then 1#32 else 0#32 :=
    hhi.trans (borrow_bit x.bv y.bv b.bv hb)
  have hx : x.val < 2 ^ 32 := x.hBounds
  have hy : y.val < 2 ^ 32 := y.hBounds
  have hval : hi.val = if x.val < y.val ∨ (x.val = y.val ∧ b.val = 1) then 1 else 0 := by
    simp only [← UScalar.bv_toNat hi, hh, BitVec.lt_def, BitVec.toNat_eq, UScalar.bv_toNat x,
      UScalar.bv_toNat y, UScalar.bv_toNat b, BitVec.toNat_ofNat]
    split <;> rfl
  simp only [core.num.U32.wrapping_sub_val_eq, UScalar.size, UScalarTy.numBits, hval]
  split <;> omega

end rind.mcu
