module
public import Rind.Armv7.Nist.Field
import Mathlib.Tactic.LinearCombination
@[expose] public section
open Aeneas Aeneas.Std Result

/-! Subtraction and the final conditional subtraction of both Montgomery reductions. -/

namespace rind.armv7.nist
open low.generic.limb32

theorem eval256_lt (x : Limbs) : eval256 x < 2 ^ 256 := by
  have h := Nat.ofDigits_lt_base_pow_length (b := 2 ^ 32) (l := x.val.map (·.val))
    (by norm_num) (fun _ hd => by
      obtain ⟨d, -, rfl⟩ := List.mem_map.mp hd
      exact d.hBounds)
  simpa [eval256] using h

theorem extend_set (x : List U32) (i : Nat) (v : U32) (h : i < x.length) :
    limbPrefix (x.set i v) (i + 1) = limbPrefix x i + (2 ^ 32) ^ i * v.val := by
  unfold limbPrefix
  rw [List.take_add_one, List.getElem?_set_self (by simpa using h), Option.toList_some,
    List.take_set_of_le (by omega)]
  rw [List.map_append, Nat.ofDigits_append, List.length_map, List.length_take, Nat.min_eq_left h.le]
  simp

private theorem sub_loop_spec (x y : Limbs) :
    p256.sub_loop { start := 0#usize, «end» := 8#usize } x y
      (Array.repeat 8#usize 0#u32) 0#u32 ⦃ r =>
      r.2.val ≤ 1 ∧ eval256 x + 2 ^ 256 * r.2.val = eval256 r.1 + eval256 y ⦄ := by
  unfold p256.sub_loop
  apply loop.spec_decr_nat (fun q => 8 - q.1.start.val)
    (fun q => q.1.end.val = 8 ∧ q.1.start.val ≤ 8 ∧ q.2.2.val ≤ 1 ∧
      limbPrefix x.val q.1.start.val + (2 ^ 32) ^ q.1.start.val * q.2.2.val =
        limbPrefix q.2.1.val q.1.start.val + limbPrefix y.val q.1.start.val)
  · rintro ⟨it, d, b⟩ ⟨he, hs, hb, hp⟩
    simp only at he hs hb hp ⊢
    unfold p256.sub_loop.body
    step as ⟨o, it', ho, he'⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      step as ⟨xi, hxi⟩
      step as ⟨yi, hyi⟩
      step with sub_borrow_spec xi yi b hb as ⟨v, b', hb', hv⟩
      step as ⟨d', hd'⟩
      refine ⟨by rw [he', he], by omega, hb', ?_, by omega⟩
      rw [hst, hd', Std.Array.set_val_eq, extend_set _ _ _ (by simp; omega),
        limbPrefix_succ x.val _ (by simp; omega), limbPrefix_succ y.val _ (by simp; omega), pow_succ]
      rw [hxi, hyi] at hv
      zify at hp hv ⊢
      linear_combination hp + (2 ^ 32 : ℤ) ^ it.start.val * hv
    · obtain ⟨rfl, -⟩ := ho
      rw [WP.spec_ok]
      have hend : it.start.val = 8 := by omega
      rw [hend] at hp
      unfold limbPrefix at hp
      rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp),
        List.take_of_length_le (by simp)] at hp
      exact ⟨hb, hp⟩
  · exact ⟨rfl, by decide, by decide, rfl⟩

theorem limbs_eq : p256.LIMBS = ok 8#usize := by
  unfold p256.LIMBS
  rw [show 256#u32 / core.num.U32.BITS = ok 8#u32 from rfl, bind_ok]
  congr 1
  apply UScalar.eq_of_val_eq
  simp

/-- The borrow bit restores one radix when the eight-limb difference wraps. -/
@[step]
theorem sub_spec (x y : Limbs) :
    p256.sub x y ⦃ r =>
      r.2.val ≤ 1 ∧ eval256 x + 2 ^ 256 * r.2.val = eval256 r.1 + eval256 y ⦄ := by
  unfold p256.sub
  rw [limbs_eq, bind_ok]
  step with sub_loop_spec x y as ⟨d, b, hb, he⟩
  simp only [low.ct.opaque, U32.Insts.RindLowCtOpaque.opaque, low.ct.opaque_u32, lift, bind_ok,
    WP.spec_ok, UScalar.cast_val_eq, UScalarTy.numBits]
  omega

private theorem opaque_u8 (b : U8) : low.ct.opaque U8.Insts.RindLowCtOpaque b = ok b := by
  simp only [low.ct.opaque, U8.Insts.RindLowCtOpaque.opaque, low.ct.opaque_u32, lift, bind_ok]
  congr 1
  apply UScalar.eq_of_val_eq
  have h : b.val < 2 ^ 8 := b.hBounds
  simp only [UScalar.cast_val_eq, UScalarTy.numBits]
  omega

/-- A single subtraction suffices below twice the modulus. The input may
occupy one extra bit. That bit cancels a borrow from the low eight words. -/
private theorem finish (x m d : Limbs) (b : U8) (t : Nat)
    (h : eval256 x + 2 ^ 256 * t < 2 * eval256 m)
    (hb : b.val ≤ 1) (hd : eval256 x + 2 ^ 256 * b.val = eval256 d + eval256 m) :
    eval256 (if b.val = 0 ∨ t = 1 then d else x) =
      (eval256 x + 2 ^ 256 * t) % eval256 m := by
  have hm := eval256_lt m
  have hl := eval256_lt d
  have hx := eval256_lt x
  split
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

@[step]
theorem reduce_spec (x m : Limbs) (h : eval256 x < 2 * eval256 m) :
    p256.reduce x m ⦃ r => eval256 r = eval256 x % eval256 m ⦄ := by
  unfold p256.reduce
  step with sub_spec x m as ⟨d, b, hb, hd⟩
  rw [opaque_u8, bind_ok]
  step with select_words_spec b d x hb as ⟨r, hr⟩
  rw [hr]
  simpa using finish x m d b 0 (by simpa using h) hb hd

private theorem final_flag (b : U8) (t : U32) (hb : b.val ≤ 1) (ht : t.val ≤ 1) :
    (b &&& ~~~(UScalar.cast .U8 t)).val = if b.val = 0 ∨ t.val = 1 then 0 else 1 := by
  have eb : b = 0#u8 ∨ b = 1#u8 := by
    rcases (show b.val = 0 ∨ b.val = 1 by omega) with h | h <;>
      first | left; exact UScalar.eq_of_val_eq h | right; exact UScalar.eq_of_val_eq h
  have et : t = 0#u32 ∨ t = 1#u32 := by
    rcases (show t.val = 0 ∨ t.val = 1 by omega) with h | h <;>
      first | left; exact UScalar.eq_of_val_eq h | right; exact UScalar.eq_of_val_eq h
  rcases eb with rfl | rfl <;> rcases et with rfl | rfl <;> decide

@[step]
theorem subtract_if_above_spec (x : Limbs) (t : U32) (m : Limbs)
    (h : eval256 x + 2 ^ 256 * t.val < 2 * eval256 m) :
    p256_mul.subtract_if_above x t m ⦃ r =>
      eval256 r = (eval256 x + 2 ^ 256 * t.val) % eval256 m ⦄ := by
  unfold p256_mul.subtract_if_above
  step with sub_spec x m as ⟨d, b, hb, hd⟩
  simp only [lift, bind_ok, opaque_u8]
  have ht : t.val ≤ 1 := by have := eval256_lt m; omega
  have hf := final_flag b t hb ht
  step with select_words_spec _ d x (by rw [hf]; split <;> decide) as ⟨r, hr⟩
  have hz : (b &&& ~~~(UScalar.cast .U8 t)).val = 0 ↔ b.val = 0 ∨ t.val = 1 := by
    rw [hf]
    split <;> omega
  simp only [hr, hz]
  exact finish x m d b t.val h hb hd

end rind.armv7.nist
