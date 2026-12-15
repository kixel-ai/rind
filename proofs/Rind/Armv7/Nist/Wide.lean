module
public import Rind.Armv7.Nist.Field
import Mathlib.Tactic.LinearCombination
@[expose] public section
open Aeneas Aeneas.Std Result

/-! The eight rows of the 32-bit P-256 product. -/

namespace rind.armv7.nist
open low.generic.limb32

/-- Interpret a partial or complete wide product in radix 2³². -/
def limbsNat (s : List U32) : Nat := Nat.ofDigits (2 ^ 32) (s.map (·.val))

theorem limbsNat_set (s : List U32) (k : Nat) (v : U32) (hk : k < s.length) :
    limbsNat (s.set k v) + (2 ^ 32) ^ k * s[k].val = limbsNat s + (2 ^ 32) ^ k * v.val := by
  have hs : s = s.take k ++ s[k] :: s.drop (k + 1) := by
    conv_lhs => rw [← List.take_append_drop k s, List.drop_eq_getElem_cons hk]
  conv_rhs => rw [hs]
  rw [List.set_eq_take_append_cons_drop, ite_eq_left hk]
  simp only [limbsNat, List.map_append, List.map_cons, Nat.ofDigits_append, Nat.ofDigits_cons,
    List.length_map, List.length_take, Nat.min_eq_left hk.le]
  ring

/-- The inner loop shared by multiplication and Montgomery reduction adds
eight products at word offset `i`. Its final carry belongs above the last
word written, and the accumulator beyond it is untouched. -/
@[step]
theorem add_multiple_spec (t : Std.Array U32 16#usize) (i : Usize) (x : Limbs) (y : U32)
    (hi : i.val < 8) :
    p256_mul.add_multiple t i x y ⦃ r =>
      limbsNat r.2.val + (2 ^ 32) ^ (i.val + 8) * r.1.val =
        limbsNat t.val + (2 ^ 32) ^ i.val * eval256 x * y.val ∧
      r.2.val.drop (i.val + 8) = t.val.drop (i.val + 8) ⦄ := by
  unfold p256_mul.add_multiple
  simp only [lift, bind_ok, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, p256_mul.add_multiple_loop]
  apply loop.spec_decr_nat (fun q => 8 - q.1.count.val)
    (fun q => q.1.iter.slice.val = x.val ∧ q.1.iter.i = q.1.count.val ∧ q.1.count.val ≤ 8 ∧
      limbsNat q.2.1.val + (2 ^ 32) ^ (i.val + q.1.count.val) * q.2.2.val =
        limbsNat t.val + (2 ^ 32) ^ i.val * limbPrefix x.val q.1.count.val * y.val ∧
      q.2.1.val.drop (i.val + 8) = t.val.drop (i.val + 8))
  · rintro ⟨it, acc, c⟩ ⟨hv, hj, hk, hp, hd⟩
    simp only at hv hj hk hp hd ⊢
    unfold p256_mul.add_multiple_loop.body
    simp only [core.iter.adapters.enumerate.IteratorEnumerate.next, core.slice.iter.IteratorSliceIter.next]
    have hl : it.iter.slice.len.val = 8 := by simp [Slice.len, hv]
    split
    · rename_i hlt
      have hk' : it.count.val < 8 := by omega
      step as ⟨next, hnext⟩
      step as ⟨k, he⟩
      step as ⟨a, ha⟩
      step as ⟨v, carry, hm⟩
      step as ⟨acc', hw⟩
      have hget : it.iter.slice[it.iter.i] = x.val[it.count.val]'(by simp; omega) := by
        change it.iter.slice.val[it.iter.i] = _
        simp only [hv, hj]
      refine ⟨hv, by omega, by omega, ?_, ?_, by omega⟩
      · rw [hw, Std.Array.set_val_eq, hnext, limbPrefix_succ _ _ (by simp; omega)]
        rw [hget, ha] at hm
        have hs := limbsNat_set acc.val k.val v (by simp; omega)
        rw [← Nat.add_assoc, pow_succ, pow_add (2 ^ 32) i.val it.count.val]
        rw [pow_add] at hp
        rw [show (2 ^ 32 : Nat) ^ k.val = (2 ^ 32) ^ i.val * (2 ^ 32) ^ it.count.val by
          rw [he, pow_add]] at hs
        zify at hs hm hp ⊢
        linear_combination hs + hp + (2 ^ 32 : ℤ) ^ i.val * (2 ^ 32 : ℤ) ^ it.count.val * hm
      · rw [hw, Std.Array.set_val_eq, List.drop_set_of_lt (by omega), hd]
    · have he : it.count.val = 8 := by omega
      rw [he] at hp
      unfold limbPrefix at hp
      rw [List.take_of_length_le (by simp)] at hp
      simpa [WP.spec_ok, eval256] using And.intro hp hd
  · simp [limbPrefix]

/-- Each product row writes the carry into a fresh zero word. -/
@[step]
theorem mul_row_spec (i : Usize) (t : Std.Array U32 16#usize) (x : Limbs) (y : U32)
    (hi : i.val < 8) (hz : t.val.drop (i.val + 8) = List.replicate (8 - i.val) 0#u32) :
    p256_mul.mul_row i t x y ⦃ r =>
      limbsNat r.val = limbsNat t.val + (2 ^ 32) ^ i.val * eval256 x * y.val ∧
      r.val.drop (i.val + 1 + 8) = List.replicate (8 - (i.val + 1)) 0#u32 ⦄ := by
  unfold p256_mul.mul_row
  step with add_multiple_spec t i x y hi as ⟨c, acc, hp, hd⟩
  step as ⟨k, hk⟩
  step as ⟨r, hr⟩
  have hlen : i.val + 8 < acc.val.length := by simp; omega
  rw [hz, show 8 - i.val = (8 - (i.val + 1)) + 1 by omega, List.replicate_succ,
    List.drop_eq_getElem_cons hlen, List.cons.injEq] at hd
  rw [hr, Std.Array.set_val_eq, hk]
  constructor
  · have hs := limbsNat_set acc.val (i.val + 8) c hlen
    rw [← hp]
    simpa [hd.1] using hs
  · rw [List.drop_set_of_lt (by omega), show i.val + 1 + 8 = i.val + 8 + 1 by omega]
    exact hd.2

/-- The product is exact before either Montgomery reduction. -/
@[step]
theorem mul_wide_spec (x y : Limbs) :
    p256_mul.mul_wide x y ⦃ r => limbsNat r.val = eval256 x * eval256 y ⦄ := by
  unfold p256_mul.mul_wide
  step*
  · rfl
  · have hy : eval256 y = limbPrefix y.val 8 := by
      unfold eval256 limbPrefix
      rw [List.take_of_length_le (by simp)]
    have hz : limbsNat (Array.repeat 16#usize 0#u32).val = 0 := by rfl
    rw [r_post, t7_post, t6_post, t5_post, t4_post, t3_post, t2_post, t1_post, hz,
      i_post, i1_post, i2_post, i3_post, i4_post, i5_post, i6_post, i7_post, hy]
    rw [limbPrefix_succ _ 7 (by simp), limbPrefix_succ _ 6 (by simp),
      limbPrefix_succ _ 5 (by simp), limbPrefix_succ _ 4 (by simp),
      limbPrefix_succ _ 3 (by simp), limbPrefix_succ _ 2 (by simp),
      limbPrefix_succ _ 1 (by simp), limbPrefix_succ _ 0 (by simp)]
    rw [show limbPrefix y.val 0 = 0 by rfl]
    ring

end rind.armv7.nist
