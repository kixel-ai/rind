module
public import Rind.Armv7.Nist.Montgomery
import Mathlib.Tactic.LinearCombination
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! The scalar Montgomery reduction. Each step cancels one more low word
and moves the outstanding carry up one word. -/

namespace rind.armv7.nist
open low.generic.limb32

private abbrev B : Nat := 2 ^ 32
private abbrev Wide := Std.Array U32 16#usize

private theorem drop_digits (a : List U32) (i : Nat) :
    limbsNat a / B ^ i = limbsNat (a.drop i) := by
  unfold limbsNat
  rw [List.map_drop]
  exact Nat.ofDigits_div_pow_eq_ofDigits_drop i (by decide) _ (fun _ h => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp h
    exact x.hBounds)

/-- The constant multiplied by the low digit is minus the inverse of n
modulo the limb radix. -/
private theorem cancel (a : Wide) (i : Nat) (hi : i < 8) (hd : B ^ i ∣ limbsNat a.val) :
    B ^ (i + 1) ∣ limbsNat a.val +
      B ^ i * n256 * (core.num.U32.wrapping_mul a.val[i]! p256_mul.N_INV_NEG).val := by
  have he := Nat.mul_div_cancel' hd
  rw [drop_digits, List.drop_eq_getElem_cons (show i < a.val.length by simp; omega)] at he
  rw [← he, Nat.mul_assoc (B ^ i) n256, ← Nat.mul_add, pow_succ]
  apply Nat.mul_dvd_mul_left
  rw [getElem!_pos a.val i (by simp; omega), Nat.dvd_iff_mod_eq_zero]
  simp only [limbsNat, List.map_cons, Nat.ofDigits_cons, core.num.U32.wrapping_mul_val_eq,
    UScalar.size, UScalarTy.numBits, p256_mul.N_INV_NEG, show (3993025615#u32).val = 3993025615 by rfl, n256, B]
  omega

private def accumulated (t a : Wide) (top : U32) (i : Nat) : Prop :=
  B ^ i ∣ limbsNat a.val ∧ ∃ q < B ^ i,
    limbsNat a.val + B ^ (i + 8) * top.val = limbsNat t.val + q * n256

private theorem reduce_loop (t : Wide) (n : Limbs) (hn : eval256 n = n256) :
    p256_mul.reduce_n_loop ⟨0#usize, 8#usize⟩ n t 0#u32 ⦃ r => accumulated t r.1 r.2 8 ⦄ := by
  unfold p256_mul.reduce_n_loop
  apply loop.spec_decr_nat (fun q => 8 - q.1.start.val)
    (fun q => q.1.end.val = 8 ∧ q.1.start.val ≤ 8 ∧ accumulated t q.2.1 q.2.2 q.1.start.val)
  · rintro ⟨it, a, top⟩ ⟨he, hs, ha⟩
    simp only at he hs ha ⊢
    unfold p256_mul.reduce_n_loop.body
    step as ⟨o, it', ho, he'⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      have hi : it.start.val < 8 := by omega
      step as ⟨x, hx⟩
      simp only [lift, bind_ok]
      let m := core.num.U32.wrapping_mul x p256_mul.N_INV_NEG
      step with add_multiple_spec a it.start n m hi as ⟨c, acc, hp, _⟩
      step as ⟨k, hk⟩
      step as ⟨y, hy⟩
      step as ⟨v, top', hv⟩
      step as ⟨r, hr⟩
      refine ⟨by rw [he', he], by omega, ?_, by omega⟩
      obtain ⟨hd, q, hq, heq⟩ := ha
      have hset := limbsNat_set acc.val k.val v (by simp; omega)
      rw [← Std.Array.set_val_eq, ← hr] at hset
      rw [hy] at hv
      rw [hn, ← hk] at hp
      have hstep : limbsNat r.val + B ^ (it'.start.val + 8) * top'.val =
          limbsNat a.val + B ^ it.start.val * n256 * m.val + B ^ (it.start.val + 8) * top.val := by
        rw [hst, show it.start.val + 1 + 8 = k.val + 1 by omega, ← hk, pow_succ B k.val]
        unfold B
        zify at hset hp hv ⊢
        linear_combination hset + hp + (2 ^ 32 : ℤ) ^ k.val * hv
      constructor
      · have hc := cancel a it.start.val hi hd
        rw [getElem!_pos a.val it.start.val (by simp; omega), ← hx, ← hst] at hc
        have high (j : Nat) (hj : it'.start.val ≤ j) (v : U32) :
            B ^ it'.start.val ∣ B ^ j * v.val :=
          dvd_mul_of_dvd_left (pow_dvd_pow B hj) _
        apply (Nat.dvd_add_iff_left (high (it'.start.val + 8) (by omega) top')).mpr
        rw [hstep]
        exact Nat.dvd_add hc (high _ (by omega) _)
      · refine ⟨q + B ^ it.start.val * m.val, ?_, ?_⟩
        · rw [hst, pow_succ]
          have hm : m.val < B := m.hBounds
          exact (Nat.add_lt_add_right hq _).trans_le (by
            rw [Nat.add_comm, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hm)
        · rw [hstep]
          zify at heq ⊢
          linear_combination heq
    · obtain ⟨rfl, -⟩ := ho
      rw [show it.start.val = 8 by omega] at ha
      exact (WP.spec_ok _).mpr ha
  · refine ⟨rfl, by simp, ?_⟩
    exact ⟨by simp, 0, by simp, by simp⟩

/-- The eight low words cancel. The high half and the outstanding carry
encode the exact quotient before the final subtraction. -/
theorem reduce_n_spec (t : Std.Array U32 16#usize) (ht : limbsNat t.val < 2 ^ 256 * n256) :
    p256_mul.reduce_n t ⦃ r => ∀ inv, 2 ^ 256 * inv % n256 = 1 % n256 →
      eval256 r = inv * limbsNat t.val % n256 ⦄ := by
  unfold p256_mul.reduce_n
  step as ⟨n, hn⟩
  rw [wordsNat_N] at hn
  step with reduce_loop t n hn as ⟨a, top, ha⟩
  obtain ⟨hd, q, hq, he⟩ := ha
  have hdiv := Nat.mul_div_cancel' hd
  rw [drop_digits] at hdiv
  simp only [lift, bind_ok]
  step as ⟨lo, hi, _, hlen, _, hhi⟩
  have hh : hi.len = 8#usize := by scalar_tac
  simp only [core.array.TryFromSharedArraySlice.try_from, hh, ↓reduceDIte, bind_ok, core.result.Result.expect]
  have hx : limbsNat hi.val = limbsNat (a.val.drop 8) := by simp [hhi]
  rw [← hn] at ht ⊢
  apply mont_finish _ _ _ _ q ht hq
  rw [eval256, Std.Array.from_val]
  change 2 ^ 256 * (limbsNat hi.val + 2 ^ 256 * top.val) = _
  rw [hx, Nat.mul_add, show 2 ^ 256 = B ^ 8 by decide, hdiv, hn, ← Nat.mul_assoc, ← pow_add]
  exact he

@[step]
theorem fs_mul_spec (x y : Limbs) (hx : eval256 x < n256) (hy : eval256 y < n256) :
    p256_mul.fs_mul x y ⦃ r => ∀ inv, 2 ^ 256 * inv % n256 = 1 % n256 →
      eval256 r = inv * eval256 x * eval256 y % n256 ⦄ := by
  unfold p256_mul.fs_mul
  step as ⟨a, ha⟩
  step with reduce_n_spec a (by rw [ha]; exact mul_bound (by unfold n256; decide) hx hy) as ⟨r, hr⟩
  simpa only [ha, Nat.mul_assoc] using hr

@[step]
theorem fs_sqr_spec (x : Limbs) (hx : eval256 x < n256) :
    p256_mul.fs_sqr x ⦃ r => ∀ inv, 2 ^ 256 * inv % n256 = 1 % n256 →
      eval256 r = inv * eval256 x ^ 2 % n256 ⦄ := by
  unfold p256_mul.fs_sqr
  step as ⟨a, ha⟩
  step with reduce_n_spec a (by rw [ha, sq]; exact mul_bound (by unfold n256; decide) hx hx) as ⟨r, hr⟩
  simpa only [ha] using hr

end rind.armv7.nist
