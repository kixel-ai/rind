module
public import Rind.Armv7.Nist.Invert
import Rind.VgNist
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! Invert a scalar with the fixed exponent n − 2. Its low two words
are processed from the high nibble down. Each digit must be nonzero,
because the table starts at the first power. -/

namespace rind.armv7.nist
open low.generic.limb32

local instance : Fact n256.Prime := ⟨prime_n256⟩

def nInv : Nat := 43790243014242295660885426880012836369732278457577312309071968676491870960761

theorem nInv_spec : 2 ^ 256 * nInv % n256 = 1 % n256 := by unfold nInv n256; decide

private abbrev Table := Std.Array Limbs 15#usize
variable {a : ZMod n256} {x y : Limbs} {i j : Nat}

private theorem fs_mul_pow (hx : Encoded x (a ^ i)) (hy : Encoded y (a ^ j)) :
    p256_mul.fs_mul x y ⦃ r => Encoded r (a ^ (i + j)) ⦄ := by
  rw [pow_add]
  apply WP.spec_mono (fs_mul_spec x y hx.bound hy.bound)
  exact fun _ h => Encoded.product nInv_spec hx hy (h _ nInv_spec)

private theorem fs_sqr (hx : Encoded x a) :
    p256_mul.fs_sqr x ⦃ r => Encoded r (a ^ 2) ⦄ := by
  apply WP.spec_mono (fs_sqr_spec x hx.bound)
  exact fun _ h => Encoded.square nInv_spec hx (h _ nInv_spec)

private theorem fs_sqr_n (hx : Encoded x (a ^ i)) (n : Usize) :
    p256.fs_invert.sqr_n x n ⦃ r => Encoded r (a ^ (i * 2 ^ n.val)) ⦄ := by
  rw [pow_mul]
  exact squares p256_mul.fs_sqr fs_sqr hx n

private def powers (a : ZMod n256) (t : Table) (n : Nat) : Prop :=
  ∀ k < n, Encoded t.val[k]! (a ^ (k + 1))

private theorem table (hx : Encoded x a) :
    p256.fs_invert_loop0 ⟨1#usize, 15#usize⟩ x (Array.repeat 15#usize x) ⦃ r => powers a r 15 ⦄ := by
  unfold p256.fs_invert_loop0
  apply loop.spec_decr_nat (fun q => 15 - q.1.start.val)
    (fun q => q.1.end.val = 15 ∧ 1 ≤ q.1.start.val ∧ q.1.start.val ≤ 15 ∧ powers a q.2 q.1.start.val)
  · rintro ⟨it, t⟩ ⟨he, hl, hu, ht⟩
    simp only at he hl hu ht ⊢
    unfold p256.fs_invert_loop0.body
    step as ⟨o, it', ho, he'⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      step as ⟨j, hj⟩
      step as ⟨u, hu'⟩
      have h := ht j.val (by omega)
      rw [← getElem!_pos] at hu'
      rw [← hu', show j.val + 1 = it.start.val by omega] at h
      have h1 : Encoded x (a ^ 1) := by simpa
      step with fs_mul_pow h h1 as ⟨v, hv⟩
      step as ⟨r, hr⟩
      refine ⟨by rw [he', he], by omega, by omega, ?_, by omega⟩
      intro k hk
      rw [hr, Std.Array.set_val_eq, getElem!_pos _ k (by simp; omega), List.getElem_set]
      split
      · subst k; exact hv
      · rw [← getElem!_pos]; exact ht k (by omega)
    · obtain ⟨rfl, -⟩ := ho
      rw [show it.start.val = 15 by omega] at ht
      exact (WP.spec_ok _).mpr ht
  · refine ⟨rfl, by simp, by simp, ?_⟩
    intro k hk
    change k < 1 at hk
    rw [show k = 0 by omega, zero_add, pow_one]
    exact hx

private theorem rev_i32 (r : core.iter.adapters.rev.Rev (core.ops.range.Range I32)) (hs : r.iter.start.val = 0) :
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepI32) r ⦃ o r' =>
      r'.iter.start = r.iter.start ∧
        (if 0 < r.iter.end.val then o = some r'.iter.end ∧ r'.iter.end.val + 1 = r.iter.end.val
          else o = none) ⦄ := by
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
  simp only [core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back,
    core.iter.range.StepI32, core.iter.range.IScalarStep, core.iter.range.IScalarStep.backward_checked]
  by_cases h : 0 < r.iter.end.val
  · have h1 : 1 ≤ r.iter.end.val := by omega
    simp [liftFun2, core.cmp.impls.PartialOrdI32.lt, hs, h, h1]
  · simp [liftFun2, core.cmp.impls.PartialOrdI32.lt, hs, h]

private def prefixN (i k : Nat) : Nat := (n256 - 2) / 2 ^ (64 * i + 4 * k)

private def digit (i k : Nat) : Nat := p256.N_MINUS_2.val[i]!.val / 2 ^ (4 * k) % 16

/-- Check the actual two words and the bounds on all 32 table lookups. -/
private theorem digits (i k : Nat) (hi : i < 2) (hk : k < 16) :
    1 ≤ digit i k ∧ digit i k ≤ 15 ∧ prefixN i k = prefixN i (k + 1) * 16 + digit i k := by
  have hall : ∀ i : Fin 2, ∀ k : Fin 16, 1 ≤ digit i k ∧ digit i k ≤ 15 ∧
      prefixN i k = prefixN i (k.val + 1) * 16 + digit i k := by
    unfold digit prefixN p256.N_MINUS_2 n256
    decide +kernel
  exact hall ⟨i, hi⟩ ⟨k, hk⟩

private theorem nibbles {t : Table} (ht : powers a t 15) (hi : i < 2)
    (hx : Encoded x (a ^ prefixN i 16)) :
    p256.fs_invert_loop1_loop0 ⟨⟨0#i32, 16#i32⟩⟩ t x p256.N_MINUS_2.val[i]!
      ⦃ r => Encoded r (a ^ prefixN i 0) ⦄ := by
  unfold p256.fs_invert_loop1_loop0
  apply loop.spec_decr_nat (fun q => q.1.iter.end.val.toNat)
    (fun q => q.1.iter.start.val = 0 ∧ 0 ≤ q.1.iter.end.val ∧ q.1.iter.end.val ≤ 16 ∧
      Encoded q.2 (a ^ prefixN i q.1.iter.end.val.toNat))
  · rintro ⟨it, r⟩ ⟨hs, hl, hu, hr⟩
    simp only at hs hl hu hr ⊢
    unfold p256.fs_invert_loop1_loop0.body
    step with rev_i32 it hs as ⟨o, it', hs', ho⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, he⟩ := ho
      simp only
      step as ⟨b, hb⟩
      step as ⟨w, hw, _⟩
      simp only [lift, bind_ok]
      step with fs_sqr_n hr 4#usize as ⟨s, hsq⟩
      let k := it'.iter.end.val.toNat
      obtain ⟨ha, hd, heq⟩ := digits i k hi (by unfold k; omega)
      have hcast : (UScalar.cast .Usize (w &&& 15#u64)).val = digit i k := by
        rw [UScalar.cast_val_eq, UScalar.val_and, hw, Nat.shiftRight_eq_div_pow,
          show (15#u64).val = 2 ^ 4 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
          show b.val.toNat = 4 * k by unfold k; omega]
        exact Nat.mod_eq_of_lt (show digit i k < 2 ^ System.Platform.numBits from
          lt_of_le_of_lt hd (by scalar_tac))
      step as ⟨j, hj⟩
      step as ⟨u, hu'⟩
      have hv := ht j.val (by omega)
      rw [← getElem!_pos] at hu'
      rw [← hu', show j.val + 1 = digit i k by omega] at hv
      step with fs_mul_pow hsq hv as ⟨v, hv'⟩
      refine ⟨by rw [hs', hs], by omega, by omega, ?_, by omega⟩
      rw [show it.iter.end.val.toNat = k + 1 by unfold k; omega] at hv'
      change Encoded v (a ^ prefixN i k)
      rw [heq]
      exact hv'
    · subst ho
      rw [show it.iter.end.val.toNat = 0 by omega] at hr
      exact (WP.spec_ok _).mpr hr
  · exact ⟨rfl, by simp, by simp, hx⟩

private theorem low_words {t : Table} (ht : powers a t 15) (hx : Encoded x (a ^ prefixN 2 0)) :
    p256.fs_invert_loop1 ⟨⟨0#usize, 2#usize⟩⟩ t x ⦃ r => Encoded r (a ^ (n256 - 2)) ⦄ := by
  unfold p256.fs_invert_loop1
  apply loop.spec_decr_nat (fun q => q.1.iter.end.val)
    (fun q => q.1.iter.start.val = 0 ∧ q.1.iter.end.val ≤ 2 ∧ Encoded q.2 (a ^ prefixN q.1.iter.end.val 0))
  · rintro ⟨it, r⟩ ⟨hs, hu, hr⟩
    simp only at hs hu hr ⊢
    unfold p256.fs_invert_loop1.body
    step with Naf.rev_next_spec it as ⟨o, it', hs', ho⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, he⟩ := ho
      simp only
      step as ⟨w, hw⟩
      rw [← getElem!_pos] at hw
      rw [hw]
      have heq : prefixN it.iter.end.val 0 = prefixN it'.iter.end.val 16 := by
        unfold prefixN
        rw [show 64 * it.iter.end.val + 4 * 0 = 64 * it'.iter.end.val + 4 * 16 by omega]
      rw [heq] at hr
      simp only [core.iter.traits.iterator.Iterator.rev.trait_default, core.iter.traits.iterator.Iterator.rev.default, bind_ok]
      step with nibbles ht (by omega : it'.iter.end.val < 2) hr as ⟨v, hv⟩
      exact ⟨by rw [hs', hs], by omega, hv, by omega⟩
    · subst ho
      rw [show it.iter.end.val = 0 by omega] at hr
      exact (WP.spec_ok _).mpr hr
  · exact ⟨rfl, by simp, hx⟩

theorem fs_invert_spec (hx : Encoded x a) :
    p256.fs_invert x ⦃ r => Encoded r a⁻¹ ⦄ := by
  unfold p256.fs_invert
  simp only [lift, bind_ok]
  have he : (Array.repeat 15#usize x).to_slice.len = 15#usize := by scalar_tac
  rw [he]
  step with table hx as ⟨t, ht⟩
  step as ⟨x4, hx4⟩
  have h4 := ht 14 (by decide)
  rw [← getElem!_pos] at hx4
  rw [← hx4] at h4
  step with fs_sqr_n h4 4#usize as ⟨_, s4⟩
  step with fs_mul_pow s4 h4 as ⟨_, h8⟩
  step with fs_sqr_n h8 8#usize as ⟨_, s8⟩
  step with fs_mul_pow s8 h8 as ⟨_, h16⟩
  step with fs_sqr_n h16 16#usize as ⟨_, s16⟩
  step with fs_mul_pow s16 h16 as ⟨_, h32⟩
  step with fs_sqr_n h32 64#usize as ⟨_, s32⟩
  step with fs_mul_pow s32 h32 as ⟨_, h96⟩
  step with fs_sqr_n h96 32#usize as ⟨_, s96⟩
  step with fs_mul_pow s96 h32 as ⟨_, h128⟩
  simp only [core.iter.traits.iterator.Iterator.rev.trait_default, core.iter.traits.iterator.Iterator.rev.default, bind_ok]
  rw [← vgNist.pow_sub_two_eq_inv (by unfold n256; decide) a]
  apply low_words ht
  norm_num [prefixN, n256] at h128 ⊢
  exact h128

end rind.armv7.nist
