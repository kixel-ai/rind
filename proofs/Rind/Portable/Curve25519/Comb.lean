module
public import Rind.Portable.Curve25519.Select
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.edwards

/-!
# `low::portable::curve25519`'s fixed-base multiplication

`base_mul` recodes a scalar below 2²⁵⁵ in signed radix 16, sums the odd
digits' rows, multiplies by 16, and adds the even digits' rows.
`curve25519_x25519base` maps the result to the Montgomery curve.
-/

namespace rind.portable
open low.portable.curve25519

/-- Digit `j` of a recoding. -/
def dig (e : Std.Array I8 64#usize) (j : Nat) : Int := e.val[j]!.val

theorem dig_set (e : Std.Array I8 64#usize) (i : Usize) (v : I8) (j : Nat) (hj : j < 64) :
    dig (e.set i v) j = if i.val = j then v.val else dig e j := by
  have hl : e.val.length = 64 := e.property
  rw [dig, dig, Std.Array.set_val_eq, getElem!_pos _ j (by simp; omega), List.getElem_set, getElem!_pos e.val j (by omega)]
  split <;> rfl

theorem digits_sum (K : Nat) : ∀ n, ∑ j ∈ Finset.range n, K / 16 ^ j % 16 * 16 ^ j = K % 16 ^ n
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by
    rw [Finset.sum_range_succ, digits_sum K n, pow_succ, Nat.mod_mul, mul_comm (16 ^ n)]

theorem words_digit (w : List U64) (hl : w.length = 4) (i : Nat) (hi : i < 64) :
    wordsNat w / 16 ^ i % 16 = w[i / 16]!.val >>> (4 * (i % 16)) % 16 := by
  rw [show (16 : Nat) ^ i = 2 ^ (4 * i) by rw [pow_mul]; norm_num, show (16 : Nat) = 2 ^ 4 from rfl]
  refine Nat.eq_of_testBit_eq fun b => ?_
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_shiftRight]
  by_cases hb : b < 4
  · rw [testBit_words w hl _ (by omega), show (b + 4 * i) / 64 = i / 2 ^ 4 by omega,
      show (b + 4 * i) % 64 = 4 * (i % 2 ^ 4) + b by omega]
  · simp [hb]

theorem bmod_small {x : Int} (h : -128 ≤ x ∧ x < 128) : Int.bmod x (2 ^ 8) = x := by
  rw [Int.bmod_def]
  split <;> omega

theorem wrapping_add_small (x y : I8) (h : -128 ≤ x.val + y.val ∧ x.val + y.val < 128) :
    (core.num.I8.wrapping_add x y).val = x.val + y.val :=
  (core.num.I8.wrapping_add_val_eq x y).trans (bmod_small h)

theorem wrapping_sub_small (x y : I8) (h : -128 ≤ x.val - y.val ∧ x.val - y.val < 128) :
    (core.num.I8.wrapping_sub x y).val = x.val - y.val :=
  (core.num.I8.wrapping_sub_val_eq x y).trans (bmod_small h)

theorem radix16_loop0_spec (k : Std.Array U64 4#usize) (e : Std.Array I8 64#usize) :
    radix16_loop0 k e 0#usize ⦃ e => ∀ j < 64, dig e j = (wordsNat k.val / 16 ^ j % 16 : Nat) ⦄ := by
  have hl : k.val.length = 4 := k.property
  unfold radix16_loop0
  apply loop.spec_decr_nat (fun s => 64 - s.2.val)
    (fun s => s.2.val ≤ 64 ∧ ∀ j < s.2.val, dig s.1 j = (wordsNat k.val / 16 ^ j % 16 : Nat))
  · rintro ⟨e, i⟩ ⟨hi, h⟩
    dsimp only at hi h ⊢
    unfold radix16_loop0.body
    split
    · step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      step as ⟨i3, h3⟩
      step as ⟨i4, h4⟩
      step as ⟨i5, h5⟩
      step as ⟨i6, h6⟩
      step as ⟨i7, h7⟩
      step as ⟨a, ha⟩
      step as ⟨i8, h8⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro j hj
      rw [ha, dig_set _ _ _ _ (by scalar_tac)]
      split
      · rename_i e
        subst e
        have h6' : i6.val = wordsNat k.val / 16 ^ i.val % 16 := by
          rw [words_digit _ hl _ (by scalar_tac), h6, UScalar.val_and, show (15#u64).val = 2 ^ 4 - 1 from rfl,
            Nat.and_two_pow_sub_one_eq_mod, h5, h4, h3, h2, ← h1, getElem!_pos k.val i1.val (by scalar_tac)]
        rw [← h6', h7, UScalar.hcast_val_eq]
        exact bmod_small ⟨by omega, by omega⟩
      · exact h j (by omega)
    · simp only [WP.spec_ok]
      exact fun j hj => h j (by scalar_tac)
  · exact ⟨by simp, by simp⟩

theorem radix16_loop1_spec (K : Int) (e : Std.Array I8 64#usize) (h : ∀ j < 64, 0 ≤ dig e j ∧ dig e j ≤ 15)
    (h63 : dig e 63 ≤ 7) (hK : ∑ j ∈ Finset.range 64, dig e j * 16 ^ j = K) :
    radix16_loop1 e 0#usize ⦃ e => (∀ j < 64, -8 ≤ dig e j ∧ dig e j ≤ 8) ∧
      ∑ j ∈ Finset.range 64, dig e j * 16 ^ j = K ⦄ := by
  unfold radix16_loop1
  apply loop.spec_decr_nat (fun s => 63 - s.2.val)
    (fun s => s.2.val ≤ 63 ∧ (∀ j < s.2.val, -8 ≤ dig s.1 j ∧ dig s.1 j ≤ 8) ∧
      (0 ≤ dig s.1 s.2.val ∧ dig s.1 s.2.val ≤ 16) ∧ (s.2.val = 63 → dig s.1 63 ≤ 8) ∧
      (s.2.val < 63 → dig s.1 63 ≤ 7) ∧
      (∀ j < 64, s.2.val < j → 0 ≤ dig s.1 j ∧ dig s.1 j ≤ 15) ∧
      ∑ j ∈ Finset.range 64, dig s.1 j * 16 ^ j = K)
  · rintro ⟨e, i⟩ ⟨hi, hlo, hat, hend, hlast, hhi, hsum⟩
    dsimp only at hi hlo hat hend hlast hhi hsum ⊢
    unfold radix16_loop1.body
    split
    · step as ⟨i1, h1⟩
      simp only [lift, bind_ok]
      step as ⟨c, hc⟩
      step as ⟨i3, h3⟩
      step as ⟨e1, he1⟩
      step as ⟨i5, h5⟩
      step as ⟨i6, h6⟩
      step as ⟨a, ha⟩
      have hl : e.val.length = 64 := e.property
      have hi1 : i1.val = dig e i.val := by rw [h1, dig, getElem!_pos e.val i.val (by scalar_tac)]
      have hc' : c.val = (dig e i.val + 8) / 16 := by
        have h8 : (8#i8).val = 8 := rfl
        rw [hc, wrapping_add_small _ _ (by omega), hi1, h8, Int.shiftRight_eq_div_pow]
        rfl
      have h3' : i3.val = 16 * c.val := by
        rw [h3, Int.shiftLeft_eq, show I8.size = 2 ^ 8 by simp [I8.size, I8.numBits]]
        refine (bmod_small ⟨?_, ?_⟩).trans ?_ <;> omega
      have hd1 : ∀ j < 64, dig e1 j = if i.val = j then dig e i.val - 16 * c.val else dig e j := by
        intro j hj
        rw [he1, dig_set _ _ _ _ hj, wrapping_sub_small _ _ (by omega), hi1, h3']
      have hi6 : i6.val = dig e i5.val := by
        have hl1 : e1.val.length = 64 := e1.property
        have := hd1 i5.val (by scalar_tac)
        rw [ite_eq_right (by omega), dig, getElem!_pos e1.val i5.val (by scalar_tac)] at this
        rw [h6, this]
      have h5n := hhi i5.val (by scalar_tac) (by omega)
      have hd : ∀ j < 64, dig a j = dig e j + (if i.val = j then -(16 * c.val) else 0) + if i5.val = j then c.val else 0 := by
        intro j hj
        rw [ha, dig_set _ _ _ _ hj, wrapping_add_small _ _ (by omega), hi6, hd1 j hj]
        split
        · subst j
          rw [ite_eq_right (by omega), add_zero]
        · split
          · subst j
            ring
          · ring
      have hin := hd i.val (by scalar_tac)
      have hin' := hd i5.val (by scalar_tac)
      rw [ite_eq_left rfl, ite_eq_right (by omega)] at hin
      rw [ite_eq_right (by omega), ite_eq_left rfl] at hin'
      refine ⟨by scalar_tac, ?_, by omega, by omega, ?_, ?_, ?_, ?_, by scalar_tac⟩
      · intro j hj
        by_cases e : j = i.val
        · subst e
          omega
        · rw [hd j (by scalar_tac), ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero]
          exact hlo j (by omega)
      · intro h63
        rw [← h63]
        have := hlast (by scalar_tac)
        rw [← h63] at this
        omega
      · intro h63
        rw [hd 63 (by omega), ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero]
        exact hlast (by omega)
      · intro j hj hlt
        rw [hd j hj, ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero]
        exact hhi j hj (by omega)
      · rw [Finset.sum_congr rfl fun j hj => by rw [hd j (Finset.mem_range.mp hj)]]
        simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_range,
          show i.val < 64 by scalar_tac, show i.val + 1 < 64 by scalar_tac, ↓reduceIte, hsum, h5, pow_succ]
        ring
    · obtain h : i.val = 63 := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨fun j hj => ?_, hsum⟩
      by_cases h' : j < i.val
      · exact hlo j h'
      · obtain rfl : j = 63 := by omega
        exact ⟨by rw [h] at hat; omega, hend h⟩
  · exact ⟨by simp, by simp, ⟨(h 0 (by omega)).1, (h 0 (by omega)).2.trans (by omega)⟩, by simp, fun _ => h63,
      fun j hj _ => h j hj, hK⟩

@[step]
theorem radix16_spec (k : Std.Array U64 4#usize) (hk : wordsNat k.val < 2 ^ 255) :
    radix16 k ⦃ e => (∀ j < 64, -8 ≤ dig e j ∧ dig e j ≤ 8) ∧
      ∑ j ∈ Finset.range 64, dig e j * 16 ^ j = wordsNat k.val ⦄ := by
  unfold radix16
  step with radix16_loop0_spec as ⟨e, he⟩
  refine radix16_loop1_spec _ _ (fun j hj => by rw [he j hj]; omega) ?_ ?_
  · rw [he 63 (by omega)]
    omega
  · rw [Finset.sum_congr rfl fun j hj => by rw [he j (Finset.mem_range.mp hj)]]
    have := digits_sum (wordsNat k.val) 64
    rw [Nat.mod_eq_of_lt (by omega)] at this
    exact_mod_cast this

/-- The digits of one parity, in radix 256. -/
def half (e : Std.Array I8 64#usize) (b n : Nat) : Int := ∑ i ∈ Finset.range n, dig e (2 * i + b) * 256 ^ i

theorem half_sum (e : Std.Array I8 64#usize) :
    ∑ j ∈ Finset.range 64, dig e j * 16 ^ j = 16 * half e 1 32 + half e 0 32 := by
  have : ∀ n, ∑ j ∈ Finset.range (2 * n), dig e j * 16 ^ j = 16 * half e 1 n + half e 0 n := by
    intro n
    induction n with
    | zero => simp [half]
    | succ n ih =>
      rw [half, half, Finset.sum_range_succ, Finset.sum_range_succ, ← half, ← half, show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, pow_succ, pow_mul]
      norm_num
      ring
  exact this 32

theorem base_mul_loop0_spec (e : Std.Array I8 64#usize) (h : ∀ j < 64, -8 ≤ dig e j ∧ dig e j ≤ 8)
    (p : Extended) (hp : IsExt p 0) :
    base_mul_loop0 e p 0#usize ⦃ r => IsExt r (half e 1 32 • Bpt) ⦄ := by
  unfold base_mul_loop0
  apply loop.spec_decr_nat (fun s => 32 - s.2.val)
    (fun s => s.2.val ≤ 32 ∧ IsExt s.1 (half e 1 s.2.val • Bpt))
  · rintro ⟨p, i⟩ ⟨hi, h0⟩
    dsimp only at hi h0 ⊢
    unfold base_mul_loop0.body
    split
    · step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      step as ⟨i3, h3⟩
      have hd : i3.val = dig e (2 * i.val + 1) := by
        rw [h3, dig, ← h1, ← h2, getElem!_pos e.val i2.val (by scalar_tac)]
      have hr := h (2 * i.val + 1) (by scalar_tac)
      rw [← hd] at hr
      step as ⟨q, hq⟩
      step as ⟨c, hc⟩
      step as ⟨p1, hp1⟩
      step as ⟨i4, h4⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [h4, half, Finset.sum_range_succ, ← half, add_smul, ← hd]
      exact hp1
    · simp only [WP.spec_ok]
      rwa [show i.val = 32 by scalar_tac] at h0
  · exact ⟨by simp, by simpa [half] using hp⟩

theorem base_mul_loop1_spec (e : Std.Array I8 64#usize) (h : ∀ j < 64, -8 ≤ dig e j ∧ dig e j ≤ 8)
    (p : Extended) (P : Point dF) (hp : IsExt p P) :
    base_mul_loop1 e p 0#usize ⦃ r => IsExt r (P + half e 0 32 • Bpt) ⦄ := by
  unfold base_mul_loop1
  apply loop.spec_decr_nat (fun s => 32 - s.2.val)
    (fun s => s.2.val ≤ 32 ∧ IsExt s.1 (P + half e 0 s.2.val • Bpt))
  · rintro ⟨p, i⟩ ⟨hi, h0⟩
    dsimp only at hi h0 ⊢
    unfold base_mul_loop1.body
    split
    · step as ⟨i1, h1⟩
      step as ⟨i3, h3⟩
      have hd : i3.val = dig e (2 * i.val + 0) := by
        rw [h3, dig, add_zero, ← h1, getElem!_pos e.val i1.val (by scalar_tac)]
      have hr := h (2 * i.val + 0) (by scalar_tac)
      rw [← hd] at hr
      step as ⟨q, hq⟩
      step as ⟨c, hc⟩
      step as ⟨p1, hp1⟩
      step as ⟨i4, h4⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [h4, half, Finset.sum_range_succ, ← half, add_smul, ← hd, ← add_assoc]
      exact hp1
    · simp only [WP.spec_ok]
      rwa [show i.val = 32 by scalar_tac] at h0
  · exact ⟨by simp, by simpa [half] using hp⟩

/-- `base_mul` is the scalar's multiple of the base point. -/
@[step]
theorem comb_spec (k : Std.Array U64 4#usize) (hk : wordsNat k.val < 2 ^ 255) :
    base_mul k ⦃ r => IsExt r (wordsNat k.val • Bpt) ⦄ := by
  unfold base_mul
  step as ⟨e, he, hsum⟩
  step as ⟨p, hp⟩
  step with base_mul_loop0_spec e he p hp as ⟨p1, hp1⟩
  step as ⟨p2, hp2⟩
  step as ⟨c, hc⟩
  step as ⟨q, hq⟩
  step as ⟨c1, hc1⟩
  step as ⟨q1, hq1⟩
  step as ⟨c2, hc2⟩
  step as ⟨q2, hq2⟩
  step as ⟨c3, hc3⟩
  step as ⟨p3, hp3⟩
  apply WP.spec_mono (base_mul_loop1_spec e he p3 _ hp3)
  intro r hr
  rw [← natCast_zsmul, ← hsum, half_sum, add_smul, mul_smul]
  convert hr using 2
  abel

end rind.portable
