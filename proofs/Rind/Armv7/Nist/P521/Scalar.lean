module
public import Rind.Armv7.Nist.P521.Pack
public import Rind.Armv7.Nist.P521.Reduction
import Mathlib.Tactic.LinearCombination
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! Scalar addition, conditional subtraction and the carry invariant shared
by the rows of the multiply and the two passes of the initial reduction. -/

namespace rind.armv7.nist.P521
set_option exponentiation.threshold 768
open low.generic.limb32

abbrev B : Nat := 2 ^ 32

theorem entire (x : Limbs521) : limbPrefix x.val 18 = eval521 x := by
  unfold limbPrefix
  rw [List.take_of_length_le (by simp)]
  rfl

theorem masked (f : U8) (x y : U32) (hf : f.val ≤ 1) :
    let m : U32 := ⟨-(core.convert.num.FromU32U8.from f).bv⟩
    (y &&& m) ||| (x &&& ~~~m) = if f.val = 0 then x else y := by
  have h : f = 0#u8 ∨ f = 1#u8 := by
    rcases (show f.val = 0 ∨ f.val = 1 by omega) with e | e
    · exact Or.inl (UScalar.eq_of_val_eq e)
    · exact Or.inr (UScalar.eq_of_val_eq e)
  apply UScalar.eq_of_val_eq
  rw [← UScalar.bv_toNat, ← UScalar.bv_toNat]
  rcases h with rfl | rfl <;>
    simp [UScalar.bv_and, core.convert.num.FromU32U8.from_bv_eq]

theorem select_words_spec (f : U8) (x y : Limbs521) (hf : f.val ≤ 1) :
    p521.select_words f x y ⦃ r => r = if f.val = 0 then x else y ⦄ := by
  unfold p521.select_words
  simp only [core.convert.IntoFrom.into, core.convert.FromU32U8, u32_zero_sub, lift, bind_ok]
  let a := if f.val = 0 then x else y
  apply WP.spec_mono (rind.from_fn_spec 18#usize 18 rfl _ _ (fun k v => v = a.val[k]!) ?_)
  · intro r hr
    apply Std.Array.ext
    apply List.ext_getElem (by simp)
    intro j hj _
    rw [← getElem!_pos, ← getElem!_pos]
    exact hr j (by simpa using hj)
  · intro i hi
    simp only [p521.select_words.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut, lift, bind_ok]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    refine ⟨rfl, ?_⟩
    rw [hu, hv, masked f _ _ hf, ← getElem!_pos, ← getElem!_pos]
    unfold a
    split <;> rfl

@[step]
theorem subtract_spec (x : Limbs521) (h : eval521 x < 2 * n521) :
    p521.subtract_n_if_above x ⦃ r => eval521 r = eval521 x % n521 ⦄ := by
  unfold p521.subtract_n_if_above
  step with split_spec p521.N as ⟨n, hn⟩
  step with sub_spec x n as ⟨d, b, hb, hd⟩
  rw [hn, wordsNat_N] at hd
  simp only [lift, bind_ok, opaque_u8]
  have he : (UScalar.cast .U8 b).val = b.val := by
    rw [UScalar.cast_val_eq, UScalarTy.numBits, Nat.mod_eq_of_lt (by omega)]
  step with select_words_spec _ d x (by rw [he]; exact hb) as ⟨r, hr⟩
  rw [hr, he]
  have := eval521_lt d
  split
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]

theorem mul_add_spec (a b c : U32) (d : U64) (hd : d.val < 2 ^ 32) :
    p521.mul_add a b c d ⦃ r => r.val = a.val + b.val * c.val + d.val ⦄ := by
  have ha : a.val < 2 ^ 32 := a.hBounds
  have hb : b.val < 2 ^ 32 := b.hBounds
  have hc : c.val < 2 ^ 32 := c.hBounds
  have hbc : b.val * c.val ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  simp only [p521.mul_add, lift, bind_ok, WP.spec_ok, core.num.U64.wrapping_add_val_eq,
    core.num.U64.wrapping_mul_val_eq, core.convert.num.FromU64U32.from_val_eq, UScalar.size, UScalarTy.numBits]
  omega

theorem halves (s : U64) :
    s >>> core.num.U32.BITS ⦃ c =>
      c.val < 2 ^ 32 ∧ (UScalar.cast .U32 s).val + 2 ^ 32 * c.val = s.val ⦄ := by
  step as ⟨c, hc, _⟩
  have hs : s.val < 2 ^ 64 := s.hBounds
  simp only [hc, Nat.shiftRight_eq_div_pow, UScalar.cast_val_eq, UScalarTy.numBits]
  omega

private theorem add_loop_spec (x y : Limbs521) :
    p521.add_loop ⟨0#usize, 18#usize⟩ x y 0#u64 (Array.repeat 18#usize 0#u32) ⦃ r =>
      r.1.val ≤ 1 ∧ eval521 x + eval521 y = eval521 r.2 + 2 ^ 576 * r.1.val ⦄ := by
  unfold p521.add_loop
  apply loop.spec_decr_nat (fun q => 18 - q.1.start.val)
    (fun q => q.1.end.val = 18 ∧ q.1.start.val ≤ 18 ∧ q.2.1.val ≤ 1 ∧
      limbPrefix x.val q.1.start.val + limbPrefix y.val q.1.start.val =
        limbPrefix q.2.2.val q.1.start.val + (2 ^ 32) ^ q.1.start.val * q.2.1.val)
  · rintro ⟨it, b, d⟩ ⟨he, hs, hb, hp⟩
    simp only at he hs hb hp ⊢
    unfold p521.add_loop.body
    step as ⟨o, it', ho, he'⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      step as ⟨xi, hxi⟩
      simp only [lift, bind_ok]
      step as ⟨yi, hyi⟩
      step with halves _ as ⟨b', _, hv⟩
      step as ⟨d', hd'⟩
      have hxi' : xi.val < 2 ^ 32 := xi.hBounds
      have hyi' : yi.val < 2 ^ 32 := yi.hBounds
      simp only [core.num.U64.wrapping_add_val_eq, core.convert.num.FromU64U32.from_val_eq,
        UScalar.size, UScalarTy.numBits] at hv
      rw [Nat.mod_eq_of_lt (show xi.val + yi.val < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show xi.val + yi.val + b.val < 2 ^ 64 by omega)] at hv
      refine ⟨by rw [he', he], by omega, by omega, ?_, by omega⟩
      rw [hst, hd', Std.Array.set_val_eq, extend_set _ _ _ (by simp; omega),
        limbPrefix_succ x.val _ (by simp; omega), limbPrefix_succ y.val _ (by simp; omega), pow_succ]
      rw [hxi, hyi] at hv ⊢
      zify at hp hv ⊢
      linear_combination hp - (2 ^ 32 : ℤ) ^ it.start.val * hv
    · obtain ⟨rfl, -⟩ := ho
      rw [WP.spec_ok]
      rw [show it.start.val = 18 by omega] at hp
      unfold limbPrefix at hp
      rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp),
        List.take_of_length_le (by simp)] at hp
      exact ⟨hb, hp⟩
  · exact ⟨rfl, by decide, by decide, rfl⟩

theorem add_spec (x y : Limbs521) (hx : eval521 x < n521) (hy : eval521 y < n521) :
    p521.add x y ⦃ r => eval521 r.1 = eval521 x + eval521 y ⦄ := by
  unfold p521.add
  rw [limbs_eq, bind_ok]
  step with add_loop_spec x y as ⟨b, d, hb, he⟩
  simp only [lift, bind_ok, WP.spec_ok]
  unfold n521 at hx hy
  omega

end rind.armv7.nist.P521
