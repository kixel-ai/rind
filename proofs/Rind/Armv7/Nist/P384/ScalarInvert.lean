module
public import Rind.Armv7.Nist.P384.Invert
import Rind.VgNist
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! Check the fixed-window exponentiation against all six words of n − 2.
The Montgomery encoding of one occupies slot zero, so zero digits also
advance the accumulator by four squarings. -/

namespace rind.armv7.nist.P384
open low.generic.limb32

set_option exponentiation.threshold 768

def nInv : Nat :=
  8213155180316830564023772752902517460134849974600554980379995049303147060140144611822562736815346652390458105321745

theorem nInv_spec : 2 ^ 384 * nInv % n384 = 1 % n384 := by unfold nInv n384; decide

private abbrev Table := Std.Array Limbs384 16#usize
variable {a : ZMod n384} {x y : Limbs384} {i j : Nat}

private theorem fs_mul_pow (hx : Encoded x (a ^ i)) (hy : Encoded y (a ^ j)) :
    p384_mul.fs_mul x y ⦃ r => Encoded r (a ^ (i + j)) ⦄ := by
  rw [pow_add]
  apply WP.spec_mono (fs_mul_spec x y hx.bound hy.bound)
  exact fun _ h => Encoded.product nInv_spec hx hy (h _ nInv_spec)

private theorem fs_sqr (hx : Encoded x a) :
    p384_mul.fs_sqr x ⦃ r => Encoded r (a ^ 2) ⦄ := by
  apply WP.spec_mono (fs_sqr_spec x hx.bound)
  exact fun _ h => Encoded.square nInv_spec hx (h _ nInv_spec)

private theorem fourth (hx : Encoded x (a ^ i)) :
    p384.fs_pow_loop1_loop0_loop0 ⟨0#i32, 4#i32⟩ x ⦃ r => Encoded r (a ^ (i * 16)) ⦄ := by
  unfold p384.fs_pow_loop1_loop0_loop0
  apply loop.spec_decr_nat (fun q => (4 - q.1.start.val).toNat)
    (fun q => q.1.end.val = 4 ∧ 0 ≤ q.1.start.val ∧ q.1.start.val ≤ 4 ∧
      Encoded q.2 (a ^ (i * 2 ^ q.1.start.val.toNat)))
  · rintro ⟨it, r⟩ ⟨he, hl, hu, hr⟩
    simp only at he hl hu hr ⊢
    unfold p384.fs_pow_loop1_loop0_loop0.body
    step with next_i32_spec it as ⟨o, it', ho, he'⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      step with fs_sqr hr as ⟨b, hb⟩
      refine ⟨by rw [he', he], by omega, by omega, ?_, by omega⟩
      rw [show it'.start.val.toNat = it.start.val.toNat + 1 by omega, pow_succ, ← mul_assoc, pow_mul _ _ 2]
      exact hb
    · obtain ⟨rfl, -⟩ := ho
      rw [show it.start.val.toNat = 4 by omega] at hr
      exact (WP.spec_ok _).mpr hr
  · exact ⟨rfl, by simp, by simp, by simpa⟩

private def powers (a : ZMod n384) (t : Table) (n : Nat) : Prop :=
  ∀ k < n, Encoded t.val[k]! (a ^ k)

private theorem table {one : Limbs384} (h1 : Encoded one (1 : ZMod n384)) (hx : Encoded x a) :
    p384.fs_pow_loop0 ⟨1#usize, 16#usize⟩ x (Array.repeat 16#usize one) ⦃ r => powers a r 16 ⦄ := by
  unfold p384.fs_pow_loop0
  apply loop.spec_decr_nat (fun q => 16 - q.1.start.val)
    (fun q => q.1.end.val = 16 ∧ 1 ≤ q.1.start.val ∧ q.1.start.val ≤ 16 ∧ powers a q.2 q.1.start.val)
  · rintro ⟨it, t⟩ ⟨he, hl, hu, ht⟩
    simp only at he hl hu ht ⊢
    unfold p384.fs_pow_loop0.body
    step as ⟨o, it', ho, he'⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      step as ⟨j, hj⟩
      step as ⟨u, hu'⟩
      have h := ht j.val (by omega)
      rw [← getElem!_pos] at hu'
      rw [← hu'] at h
      have hx1 : Encoded x (a ^ 1) := by simpa
      step with fs_mul_pow h hx1 as ⟨v, hv⟩
      step as ⟨r, hr⟩
      refine ⟨by rw [he', he], by omega, by omega, ?_, by omega⟩
      intro k hk
      rw [hr, Std.Array.set_val_eq, getElem!_pos _ k (by simp; omega), List.getElem_set]
      split
      · subst k; rwa [show j.val + 1 = it.start.val by omega] at hv
      · rw [← getElem!_pos]; exact ht k (by omega)
    · obtain ⟨rfl, -⟩ := ho
      rw [show it.start.val = 16 by omega] at ht
      exact (WP.spec_ok _).mpr ht
  · refine ⟨rfl, by simp, by simp, ?_⟩
    intro k hk
    change k < 1 at hk
    rw [show k = 0 by omega, pow_zero]
    exact h1

private def prefixN (i k : Nat) : Nat := (n384 - 2) / 2 ^ (64 * i + 4 * k)

private def digit (i k : Nat) : Nat := p384.N_MINUS_2.val[i]!.val / 2 ^ (4 * k) % 16

/-- Check the actual six words and the bounds on all 96 table lookups. -/
private theorem digits (i k : Nat) (hi : i < 6) (hk : k < 16) :
    digit i k ≤ 15 ∧ prefixN i k = prefixN i (k + 1) * 16 + digit i k := by
  have hall : ∀ i : Fin 6, ∀ k : Fin 16, digit i k ≤ 15 ∧
      prefixN i k = prefixN i (k.val + 1) * 16 + digit i k := by
    unfold digit prefixN p384.N_MINUS_2 n384
    decide +kernel
  exact hall ⟨i, hi⟩ ⟨k, hk⟩

private theorem nibbles {t : Table} (ht : powers a t 16) (hi : i < 6)
    (hx : Encoded x (a ^ prefixN i 16)) :
    p384.fs_pow_loop1_loop0 ⟨⟨0#i32, 16#i32⟩⟩ t x p384.N_MINUS_2.val[i]!
      ⦃ r => Encoded r (a ^ prefixN i 0) ⦄ := by
  unfold p384.fs_pow_loop1_loop0
  apply loop.spec_decr_nat (fun q => q.1.iter.end.val.toNat)
    (fun q => q.1.iter.start.val = 0 ∧ 0 ≤ q.1.iter.end.val ∧ q.1.iter.end.val ≤ 16 ∧
      Encoded q.2 (a ^ prefixN i q.1.iter.end.val.toNat))
  · rintro ⟨it, r⟩ ⟨hs, hl, hu, hr⟩
    simp only at hs hl hu hr ⊢
    unfold p384.fs_pow_loop1_loop0.body
    step with rev_i32 it hs as ⟨o, it', hs', ho⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, he⟩ := ho
      simp only
      step with fourth hr as ⟨s, hsq⟩
      step as ⟨b, hb⟩
      step as ⟨w, hw, _⟩
      simp only [lift, bind_ok]
      let k := it'.iter.end.val.toNat
      obtain ⟨hd, heq⟩ := digits i k hi (by unfold k; omega)
      have hcast : (UScalar.cast .Usize (w &&& 15#u64)).val = digit i k := by
        rw [UScalar.cast_val_eq, UScalar.val_and, hw, Nat.shiftRight_eq_div_pow,
          show (15#u64).val = 2 ^ 4 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
          show b.val.toNat = 4 * k by unfold k; omega]
        exact Nat.mod_eq_of_lt (show digit i k < 2 ^ System.Platform.numBits from
          lt_of_le_of_lt hd (by scalar_tac))
      step as ⟨u, hu'⟩
      have hv := ht (digit i k) (by omega)
      rw [← getElem!_pos, hcast] at hu'
      rw [← hu'] at hv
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

private theorem words {t : Table} (ht : powers a t 16) (hx : Encoded x (a ^ prefixN 6 0)) :
    p384.fs_pow_loop1 ⟨⟨0#usize, 6#usize⟩⟩ p384.N_MINUS_2 t x ⦃ r => Encoded r (a ^ (n384 - 2)) ⦄ := by
  unfold p384.fs_pow_loop1
  apply loop.spec_decr_nat (fun q => q.1.iter.end.val)
    (fun q => q.1.iter.start.val = 0 ∧ q.1.iter.end.val ≤ 6 ∧ Encoded q.2 (a ^ prefixN q.1.iter.end.val 0))
  · rintro ⟨it, r⟩ ⟨hs, hu, hr⟩
    simp only at hs hu hr ⊢
    unfold p384.fs_pow_loop1.body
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
      step with nibbles ht (by omega : it'.iter.end.val < 6) hr as ⟨v, hv⟩
      exact ⟨by rw [hs', hs], by omega, hv, by omega⟩
    · subst ho
      rw [show it.iter.end.val = 0 by omega] at hr
      exact (WP.spec_ok _).mpr hr
  · exact ⟨rfl, by simp, hx⟩

theorem fs_invert_spec (hx : Encoded x a) :
    p384.fs_pow x p384.N_MINUS_2 ⦃ r => Encoded r a⁻¹ ⦄ := by
  unfold p384.fs_pow
  step with fiat_p384_scalar_set_one_spec _ as ⟨one, he⟩
  have h1 : Encoded one (1 : ZMod n384) := by
    refine ⟨by rw [he]; exact Nat.mod_lt _ n384_prime.pos, ?_⟩
    rw [he, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat, mul_one]
  simp only [lift, bind_ok]
  have hl : (Array.repeat 16#usize one).to_slice.len = 16#usize := by scalar_tac
  rw [hl]
  step with table h1 hx as ⟨t, ht⟩
  simp only [core.iter.traits.iterator.Iterator.rev.trait_default, core.iter.traits.iterator.Iterator.rev.default, bind_ok]
  rw [← vgNist.pow_sub_two_eq_inv (by unfold n384; decide) a]
  apply words ht
  rw [show prefixN 6 0 = 0 by unfold prefixN n384; decide, pow_zero]
  exact h1

end rind.armv7.nist.P384
