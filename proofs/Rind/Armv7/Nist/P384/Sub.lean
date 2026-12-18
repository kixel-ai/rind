module
public import Rind.Armv7.Nist.P384.Field
import Mathlib.Tactic.LinearCombination
@[expose] public section
open Aeneas Aeneas.Std Result

/-! Subtraction and the final conditional subtraction of both Montgomery reductions. -/

namespace rind.armv7.nist.P384
set_option exponentiation.threshold 768
open low.generic.limb32

theorem eval384_lt (x : Limbs384) : eval384 x < 2 ^ 384 := by
  have h := Nat.ofDigits_lt_base_pow_length (b := 2 ^ 32) (l := x.val.map (·.val))
    (by norm_num) (fun _ hd => by
      obtain ⟨d, -, rfl⟩ := List.mem_map.mp hd
      exact d.hBounds)
  simpa [eval384] using h

private theorem sub_loop_spec (x y : Limbs384) :
    p384.sub_loop { start := 0#usize, «end» := 12#usize } x y
      (Array.repeat 12#usize 0#u32) 0#u32 ⦃ r =>
      r.2.val ≤ 1 ∧ eval384 x + 2 ^ 384 * r.2.val = eval384 r.1 + eval384 y ⦄ := by
  unfold p384.sub_loop
  apply loop.spec_decr_nat (fun q => 12 - q.1.start.val)
    (fun q => q.1.end.val = 12 ∧ q.1.start.val ≤ 12 ∧ q.2.2.val ≤ 1 ∧
      limbPrefix x.val q.1.start.val + (2 ^ 32) ^ q.1.start.val * q.2.2.val =
        limbPrefix q.2.1.val q.1.start.val + limbPrefix y.val q.1.start.val)
  · rintro ⟨it, d, b⟩ ⟨he, hs, hb, hp⟩
    simp only at he hs hb hp ⊢
    unfold p384.sub_loop.body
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
      have hend : it.start.val = 12 := by omega
      rw [hend] at hp
      unfold limbPrefix at hp
      rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp),
        List.take_of_length_le (by simp)] at hp
      exact ⟨hb, hp⟩
  · exact ⟨rfl, by decide, by decide, rfl⟩

theorem limbs_eq : p384.LIMBS = ok 12#usize := by
  unfold p384.LIMBS
  rw [show 384#u32 / core.num.U32.BITS = ok 12#u32 from rfl, bind_ok]
  congr 1
  apply UScalar.eq_of_val_eq
  simp

/-- The borrow bit restores one radix when the twelve-limb difference wraps. -/
@[step]
theorem sub_spec (x y : Limbs384) :
    p384.sub x y ⦃ r =>
      r.2.val ≤ 1 ∧ eval384 x + 2 ^ 384 * r.2.val = eval384 r.1 + eval384 y ⦄ := by
  unfold p384.sub
  rw [limbs_eq, bind_ok]
  step with sub_loop_spec x y as ⟨d, b, hb, he⟩
  simp only [low.ct.opaque, U32.Insts.RindLowCtOpaque.opaque, low.ct.opaque_u32, lift, bind_ok,
    WP.spec_ok, UScalar.cast_val_eq, UScalarTy.numBits]
  omega

/-- A single subtraction suffices below twice the modulus. The input may
occupy one extra bit. That bit cancels a borrow from the low twelve words. -/
private theorem finish (x m d : Limbs384) (b : U8) (t : Nat)
    (h : eval384 x + 2 ^ 384 * t < 2 * eval384 m)
    (hb : b.val ≤ 1) (hd : eval384 x + 2 ^ 384 * b.val = eval384 d + eval384 m) :
    eval384 (if b.val = 0 ∨ t = 1 then d else x) =
      (eval384 x + 2 ^ 384 * t) % eval384 m := by
  have hm := eval384_lt m
  have hl := eval384_lt d
  have hx := eval384_lt x
  split
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

@[step]
theorem subtract_if_above_spec (x : Limbs384) (t : U32) (m : Limbs384)
    (h : eval384 x + 2 ^ 384 * t.val < 2 * eval384 m) :
    p384.subtract_if_above x t m ⦃ r =>
      eval384 r = (eval384 x + 2 ^ 384 * t.val) % eval384 m ⦄ := by
  unfold p384.subtract_if_above
  step with sub_spec x m as ⟨d, b, hb, hd⟩
  simp only [lift, bind_ok, opaque_u8]
  have ht : t.val ≤ 1 := by have := eval384_lt m; omega
  have hf := final_flag b t hb ht
  step with fiat_p384_selectznz_spec _ _ d x (by rw [hf]; split <;> decide) as ⟨r, hr⟩
  have hz : (b &&& ~~~(UScalar.cast .U8 t)).val = 0 ↔ b.val = 0 ∨ t.val = 1 := by
    rw [hf]
    split <;> omega
  simp only [hr, hz]
  exact finish x m d b t.val h hb hd

@[step]
theorem reduce_spec (x m : Limbs384) (h : eval384 x < 2 * eval384 m) :
    p384.reduce x m ⦃ r => eval384 r = eval384 x % eval384 m ⦄ := by
  simpa [p384.reduce] using subtract_if_above_spec x 0#u32 m (by simpa using h)

end rind.armv7.nist.P384
