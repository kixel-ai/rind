module
public import Rind.Armv7.Nist.Limbs
import Mathlib.Tactic.LinearCombination
@[expose] public section
open Aeneas Aeneas.Std Result

/-! Scalar arithmetic uses eighteen saturated limbs, with no unsaturated field conversions. -/

namespace rind.armv7.nist.P521
set_option exponentiation.threshold 768
open low.generic.limb32

abbrev Limbs521 := Std.Array U32 18#usize

/-- Scalars use the full 576-bit representation, including the top 55 bits. -/
def eval521 (x : Limbs521) : Nat := limbsNat x.val

theorem eval521_lt (x : Limbs521) : eval521 x < 2 ^ 576 := by
  have h := Nat.ofDigits_lt_base_pow_length (b := 2 ^ 32) (l := x.val.map (·.val))
    (by norm_num) (fun _ hd => by
      obtain ⟨d, -, rfl⟩ := List.mem_map.mp hd
      exact d.hBounds)
  simpa [eval521, limbsNat] using h

private theorem sub_loop_spec (x y : Limbs521) :
    p521.sub_loop { start := 0#usize, «end» := 18#usize } x y
      0#u32 (Array.repeat 18#usize 0#u32) ⦃ r =>
      r.1.val ≤ 1 ∧ eval521 x + 2 ^ 576 * r.1.val = eval521 r.2 + eval521 y ⦄ := by
  unfold p521.sub_loop
  apply loop.spec_decr_nat (fun q => 18 - q.1.start.val)
    (fun q => q.1.end.val = 18 ∧ q.1.start.val ≤ 18 ∧ q.2.1.val ≤ 1 ∧
      limbPrefix x.val q.1.start.val + (2 ^ 32) ^ q.1.start.val * q.2.1.val =
        limbPrefix q.2.2.val q.1.start.val + limbPrefix y.val q.1.start.val)
  · rintro ⟨it, b, d⟩ ⟨he, hs, hb, hp⟩
    simp only at he hs hb hp ⊢
    unfold p521.sub_loop.body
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
      have hend : it.start.val = 18 := by omega
      rw [hend] at hp
      unfold limbPrefix at hp
      rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp),
        List.take_of_length_le (by simp)] at hp
      exact ⟨hb, hp⟩
  · exact ⟨rfl, by decide, by decide, rfl⟩

theorem limbs_eq : p521.LIMBS = ok 18#usize := by
  unfold p521.LIMBS
  rw [show 576#u32 / core.num.U32.BITS = ok 18#u32 from rfl, bind_ok]
  congr 1
  apply UScalar.eq_of_val_eq
  simp

/-- The borrow bit restores one radix when the eighteen-limb difference wraps. -/
@[step]
theorem sub_spec (x y : Limbs521) :
    p521.sub x y ⦃ r =>
      r.2.val ≤ 1 ∧ eval521 x + 2 ^ 576 * r.2.val = eval521 r.1 + eval521 y ⦄ := by
  unfold p521.sub
  rw [limbs_eq, bind_ok]
  step with sub_loop_spec x y as ⟨b, d, hb, he⟩
  simp only [low.ct.opaque, U32.Insts.RindLowCtOpaque.opaque, low.ct.opaque_u32, bind_ok, WP.spec_ok]
  exact ⟨hb, he⟩

end rind.armv7.nist.P521
