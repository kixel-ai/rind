module
public import Rind.Portable.Edwards32.Curve25519.FiatScalar
public import Rind.RsaLemmas
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! # `low::portable::curve25519`'s scalars as fiat-crypto's limbs, 32-bit ones -/

namespace rind.portable.edwards32
open rind.portable.edwards32.low.portable.curve25519

theorem get_set {α : Type} [Inhabited α] (l : List α) {i m : Nat} (v : α) (hi : i < l.length) :
    (l.set i v)[m]! = if m = i then v else l[m]! := by
  split
  · subst m; simp [hi]
  · rename_i h; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

/-- The number the first `i` words' halves write. -/
theorem halves_step (r : List U32) (hl : r.length = 8) (i : Nat) (hi : i < 4) :
    Nat.ofDigits (2 ^ 32) ((r.take (2 * (i + 1))).map (·.val)) =
      Nat.ofDigits (2 ^ 32) ((r.take (2 * i)).map (·.val)) + 2 ^ (64 * i) * (r[2 * i]!.val + 2 ^ 32 * r[2 * i + 1]!.val) := by
  match r, hl with
  | [a, b, c, d, e, f, g, h], _ =>
    interval_cases i <;> simp [Nat.ofDigits] <;> ring

theorem words_step (w : List U64) (hl : w.length = 4) (i : Nat) (hi : i < 4) :
    wordsNat (w.take (i + 1)) = wordsNat (w.take i) + 2 ^ (64 * i) * w[i]!.val := by
  match w, hl with
  | [a, b, c, d], _ => interval_cases i <;> simp [wordsNat, Nat.ofDigits] <;> ring

@[step]
theorem mont_spec (x : Std.Array U64 4#usize) : mont x ⦃ r => montNat r = wordsNat x.val ⦄ := by
  have hx : x.val.length = 4 := x.property
  unfold mont mont_loop
  apply WP.spec_bind (Pₘ := fun r => montNat r = wordsNat x.val)
  · apply loop.spec_decr_nat (fun s => 4 - s.2.val)
      (fun s => s.2.val ≤ 4 ∧
        Nat.ofDigits (2 ^ 32) ((s.1.val.take (2 * s.2.val)).map (·.val)) = wordsNat (x.val.take s.2.val))
    · rintro ⟨r, i⟩ ⟨hi, h⟩
      simp only at hi h ⊢
      have hr : r.val.length = 8 := r.property
      unfold mont_loop.body
      split
      · have hi4 : i.val < 4 := by scalar_tac
        step as ⟨w, hw⟩
        step as ⟨j, hj⟩
        step as ⟨lo, hlo⟩
        step as ⟨r1, hr1⟩
        step as ⟨u, hu⟩
        step as ⟨j1, hj1⟩
        step as ⟨hi', hhi⟩
        step as ⟨r2, hr2⟩
        step as ⟨i1, hi1⟩
        have hx' : ∀ m (hm : m < 8), r2.val[m]! = if m = 2 * i.val + 1 then hi' else if m = 2 * i.val then lo else r.val[m]! := by
          intro m hm
          rw [hr2, hr1, Std.Array.set_val_eq, Std.Array.set_val_eq, hj1, hj, get_set _ _ (by simp [hr]; omega),
            get_set _ _ (by simp [hr]; omega)]
        have hr2l : r2.val.length = 8 := r2.property
        have ht : r2.val.take (2 * i.val) = r.val.take (2 * i.val) := by
          rw [hr2, hr1, Std.Array.set_val_eq, Std.Array.set_val_eq, List.take_set_of_le (by omega),
            List.take_set_of_le (by omega)]
        refine ⟨by omega, ?_, by omega⟩
        rw [hi1, halves_step r2.val hr2l i.val hi4, words_step x.val hx i.val hi4, ht, h, hx' _ (by omega),
          hx' _ (by omega), getElem!_pos x.val i.val (by omega), ← hw]
        have hwb : w.val < 2 ^ 64 := w.hBounds
        simp only [↓reduceIte, show (2 * i.val = 2 * i.val + 1) = False by simp, hlo, hhi,
          UScalar.cast_val_eq, hu, Nat.shiftRight_eq_div_pow, UScalarTy.numBits]
        rw [Nat.mod_eq_of_lt (show w.val / 2 ^ 32 < 2 ^ 32 by omega), Nat.mod_add_div]
      · simp only [WP.spec_ok]
        have : i.val = 4 := by scalar_tac
        rw [this, List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at h
        exact h
    · simp [wordsNat]
  · intro r h
    simpa [WP.spec_ok] using h

@[step]
theorem unmont_spec (x : Mont) : unmont x ⦃ r => wordsNat r.val = montNat x ⦄ := by
  have hx : x.val.length = 8 := x.property
  unfold unmont unmont_loop
  apply loop.spec_decr_nat (fun s => 4 - s.2.2.val)
    (fun s => s.1 = x ∧ s.2.2.val ≤ 4 ∧
      wordsNat (s.2.1.val.take s.2.2.val) = Nat.ofDigits (2 ^ 32) ((x.val.take (2 * s.2.2.val)).map (·.val)))
  · rintro ⟨x', r, i⟩ ⟨rfl, hi, h⟩
    simp only at hi h ⊢
    have hr : r.val.length = 4 := r.property
    unfold unmont_loop.body
    split
    · have hi4 : i.val < 4 := by scalar_tac
      step as ⟨j, hj⟩
      step as ⟨a, ha⟩
      step as ⟨a', ha'⟩
      step as ⟨j1, hj1⟩
      step as ⟨b, hb⟩
      step as ⟨b', hb'⟩
      step as ⟨c, hc⟩
      step as ⟨w, hw⟩
      step as ⟨r1, hr1⟩
      step as ⟨i1, hi1⟩
      have hx8 : x'.val.length = 8 := x'.property
      have hal : a.val < 2 ^ 32 := a.hBounds
      have hbl : b.val < 2 ^ 32 := b.hBounds
      have hwv : w.val = a.val + 2 ^ 32 * b.val := by
        rw [hw, UScalar.val_or, hc, ha', hb']
        simp only [UScalar.cast_val_eq, UScalarTy.numBits, U64.size, U64.numBits]
        rw [Nat.mod_eq_of_lt (show a.val < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b.val < 2 ^ 64 by omega),
          Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show b.val * 2 ^ 32 < 2 ^ 64 by omega), Nat.or_comm, Nat.mul_comm,
          ← Nat.two_pow_add_eq_or_of_lt hal, Nat.add_comm]
      have hr1l : r1.val.length = 4 := r1.property
      have ht : r1.val.take i.val = r.val.take i.val := by
        rw [hr1, Std.Array.set_val_eq, List.take_set_of_le (by omega)]
      have hri : r1.val[i.val]! = w := by
        rw [hr1, Std.Array.set_val_eq, get_set _ _ (by omega)]; simp
      refine ⟨by omega, ?_, by omega⟩
      rw [hi1, halves_step x'.val hx i.val hi4, words_step r1.val hr1l i.val hi4, ht, h, hri, hwv,
        getElem!_pos x'.val (2 * i.val) (by rw [hx8]; omega),
        getElem!_pos x'.val (2 * i.val + 1) (by rw [hx8]; omega)]
      congr 3
      · simp only [ha, hj]
      · simp only [hb, hj1, hj]
    · simp only [WP.spec_ok]
      have : i.val = 4 := by scalar_tac
      rw [this, List.take_of_length_le (by omega), List.take_of_length_le (by rw [hx])] at h
      exact h
  · simp [wordsNat]

end rind.portable.edwards32
