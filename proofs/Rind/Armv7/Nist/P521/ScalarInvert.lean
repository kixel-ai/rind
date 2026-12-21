module
public import Rind.Armv7.Nist.P521.Montgomery
public import Rind.Armv7.Nist.Inverse
public import Rind.Armv7.Naf
public import Rind.P521Group
import Rind.VgNist
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! The exponent is public. Skipping the zero prefix leaves the
Montgomery encoding of one in the accumulator, just as processing
each leading zero would. -/

namespace rind.armv7.nist.P521
open low.generic.limb32
set_option exponentiation.threshold 1152

structure Residue (x : Limbs521) (a : ZMod n521) : Prop where
  bound : eval521 x < n521
  val : (eval521 x : ZMod n521) = 2 ^ 576 * a

private abbrev Table := Std.Array Limbs521 16#usize
variable {a b : ZMod n521} {x y : Limbs521} {i j : Nat}

theorem cancel_radix : (nInv : ZMod n521) * 2 ^ 576 = 1 := by
  have h := congrArg (fun n : Nat => (n : ZMod n521)) nInv_spec
  simpa only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one, mul_comm] using h

theorem Residue.decoded (hx : Residue x a) : nInv * eval521 x % n521 = a.val := by
  rw [← ZMod.val_natCast, Nat.cast_mul, hx.val, ← mul_assoc, cancel_radix, one_mul]

theorem encode_spec (x : Limbs521) (hx : eval521 x < n521) (mm : Limbs521)
    (hm : eval521 mm = wordsNat p521.MM.val) :
    p521.mont_mul x mm ⦃ r => Residue r (eval521 x : ZMod n521) ⦄ := by
  have hm' : eval521 mm = 2 ^ 1152 % n521 := by rw [hm]; unfold p521.MM n521; decide
  apply WP.spec_mono (mont_mul_spec x mm hx (by rw [hm']; exact Nat.mod_lt _ n521_prime.pos))
  intro r hr
  refine ⟨by rw [hr]; exact Nat.mod_lt _ n521_prime.pos, ?_⟩
  rw [hr, hm', ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow,
    Nat.cast_ofNat, show 1152 = 576 + 576 by decide, pow_add, mul_right_comm, ← mul_assoc, cancel_radix, one_mul]

private theorem mul_residue (hx : Residue x a) (hy : Residue y b) :
    p521.mont_mul x y ⦃ r => Residue r (a * b) ⦄ := by
  apply WP.spec_mono (mont_mul_spec x y hx.bound hy.bound)
  intro r hr
  refine ⟨by rw [hr]; exact Nat.mod_lt _ n521_prime.pos, ?_⟩
  rw [hr, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, hx.val, hy.val,
    ← mul_assoc (nInv : ZMod n521) (2 ^ 576) a, cancel_radix, one_mul]
  ring

private theorem product (hx : Residue x (a ^ i)) (hy : Residue y (a ^ j)) :
    p521.mont_mul x y ⦃ r => Residue r (a ^ (i + j)) ⦄ := by
  rw [pow_add]
  exact mul_residue hx hy

private theorem square (hx : Residue x a) :
    p521.mont_mul x x ⦃ r => Residue r (a ^ 2) ⦄ := by
  rw [sq]
  exact mul_residue hx hx

private theorem fourth (hx : Residue x (a ^ i)) :
    p521.mont_pow_loop1_loop0 ⟨0#i32, 4#i32⟩ x ⦃ r => Residue r (a ^ (i * 16)) ⦄ := by
  unfold p521.mont_pow_loop1_loop0
  apply loop.spec_decr_nat (fun q => (4 - q.1.start.val).toNat)
    (fun q => q.1.end.val = 4 ∧ 0 ≤ q.1.start.val ∧ q.1.start.val ≤ 4 ∧
      Residue q.2 (a ^ (i * 2 ^ q.1.start.val.toNat)))
  · rintro ⟨it, r⟩ ⟨he, hl, hu, hr⟩
    simp only at he hl hu hr ⊢
    unfold p521.mont_pow_loop1_loop0.body
    step with next_i32_spec it as ⟨o, it', ho, he'⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      step with square hr as ⟨b, hb⟩
      refine ⟨by rw [he', he], by omega, by omega, ?_, by omega⟩
      rw [show it'.start.val.toNat = it.start.val.toNat + 1 by omega, pow_succ, ← mul_assoc, pow_mul _ _ 2]
      exact hb
    · obtain ⟨rfl, -⟩ := ho
      rw [show it.start.val.toNat = 4 by omega] at hr
      exact (WP.spec_ok _).mpr hr
  · exact ⟨rfl, by simp, by simp, by simpa⟩

private def powers (a : ZMod n521) (t : Table) (n : Nat) : Prop :=
  ∀ k < n, Residue t.val[k]! (a ^ k)

private theorem table {one : Limbs521} (h1 : Residue one (1 : ZMod n521)) (hx : Residue x a) :
    p521.mont_pow_loop0 ⟨1#usize, 16#usize⟩ x (Array.repeat 16#usize one) ⦃ r => powers a r 16 ⦄ := by
  unfold p521.mont_pow_loop0
  apply loop.spec_decr_nat (fun q => 16 - q.1.start.val)
    (fun q => q.1.end.val = 16 ∧ 1 ≤ q.1.start.val ∧ q.1.start.val ≤ 16 ∧ powers a q.2 q.1.start.val)
  · rintro ⟨it, t⟩ ⟨he, hl, hu, ht⟩
    simp only at he hl hu ht ⊢
    unfold p521.mont_pow_loop0.body
    step as ⟨o, it', ho, he'⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      step as ⟨j, hj⟩
      step as ⟨u, hu'⟩
      have h := ht j.val (by omega)
      rw [← getElem!_pos] at hu'
      rw [← hu'] at h
      have hx1 : Residue x (a ^ 1) := by simpa
      step with product h hx1 as ⟨v, hv⟩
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

private def prefixN (i : Nat) : Nat := (n521 - 2) / 16 ^ i

private def nibble (i : Nat) : Nat := p521.N_MINUS_2.val[i / 16]!.val / 2 ^ (4 * (i % 16)) % 16

private theorem nibble_eq (i : Nat) (hi : i < 144) :
    nibble i < 16 ∧ prefixN i = prefixN (i + 1) * 16 + nibble i := by
  have h : ∀ i : Fin 144, nibble i < 16 ∧ prefixN i = prefixN (i.val + 1) * 16 + nibble i := by
    unfold prefixN nibble p521.N_MINUS_2 n521
    decide +kernel
  exact h ⟨i, hi⟩

private theorem exponent {t : Table} (ht : powers a t 16) (hx : Residue x (a ^ prefixN 144)) :
    p521.mont_pow_loop1 ⟨⟨0#usize, 144#usize⟩⟩ p521.N_MINUS_2 t x false
      ⦃ r => Residue r (a ^ (n521 - 2)) ⦄ := by
  unfold p521.mont_pow_loop1
  apply loop.spec_decr_nat (fun q => q.1.iter.end.val)
    (fun q => q.1.iter.start.val = 0 ∧ q.1.iter.end.val ≤ 144 ∧
      Residue q.2.1 (a ^ prefixN q.1.iter.end.val) ∧ (q.2.2 = false → prefixN q.1.iter.end.val = 0))
  · rintro ⟨it, r, flag⟩ ⟨hs, hu, hr, hf⟩
    simp only at hs hu hr hf ⊢
    unfold p521.mont_pow_loop1.body
    step with Naf.rev_next_spec it as ⟨o, it', hs', ho⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, he⟩ := ho
      simp only
      step as ⟨j, hj⟩
      step as ⟨w, hw⟩
      step as ⟨k, hk⟩
      step as ⟨b, hb⟩
      step as ⟨v, hv, _⟩
      let i := it'.iter.end.val
      obtain ⟨hd, hi⟩ := nibble_eq i (by unfold i; omega)
      have hcast : (UScalar.cast .Usize (v &&& 15#u64)).val = nibble i := by
        rw [UScalar.cast_val_eq, UScalar.val_and, hv, Nat.shiftRight_eq_div_pow,
          show (15#u64).val = 2 ^ 4 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod, hb, hk,
          hw, ← getElem!_pos, hj]
        exact Nat.mod_eq_of_lt (show nibble i < 2 ^ System.Platform.numBits from
          hd.trans_le (by scalar_tac))
      rw [← he] at hr hf
      have loops : p521.mont_pow_loop1_loop1 = p521.mont_pow_loop1_loop0 := by rfl
      simp only [lift, bind_ok, loops]
      by_cases hskip : flag = false ∧ (UScalar.cast .Usize (v &&& 15#u64)) = 0#usize
      · obtain ⟨hflag, hzero⟩ := hskip
        have h := hf hflag
        have h0 : nibble i = 0 := by rw [← hcast, hzero]; rfl
        rw [h, h0, Nat.zero_mul, Nat.add_zero] at hi
        simp only [hflag, hzero, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        exact ⟨by rw [hs', hs], by omega, by rw [hi]; rwa [h] at hr, fun _ => hi, by omega⟩
      · have hdo {α : Type} (x y : α) :
            (if flag = true then x else if UScalar.cast .Usize (v &&& 15#u64) = 0#usize then y else x) = x := by
          cases flag <;> simp_all only [Bool.false_eq_true, ↓reduceIte, true_and]
        rw [hdo]
        step with fourth hr as ⟨s, hsq⟩
        step as ⟨u, hu'⟩
        have hv' := ht (nibble i) hd
        rw [← getElem!_pos, hcast] at hu'
        rw [← hu'] at hv'
        step with product hsq hv' as ⟨out, hout⟩
        refine ⟨by rw [hs', hs], by omega, ?_, by simp, by omega⟩
        rw [hi]
        exact hout
    · rw [ho]
      rw [show it.iter.end.val = 0 by omega, show prefixN 0 = n521 - 2 by simp [prefixN]] at hr
      exact (WP.spec_ok _).mpr hr
  · exact ⟨rfl, by simp, hx, fun _ => by change prefixN 144 = 0; unfold prefixN n521; decide⟩

theorem mont_pow_spec (hx : Residue x a) :
    p521.mont_pow x p521.N_MINUS_2 ⦃ r => Residue r a⁻¹ ⦄ := by
  unfold p521.mont_pow
  step with split_spec p521.ONE as ⟨u, hu⟩
  step with split_spec p521.MM as ⟨v, hv⟩
  rw [show wordsNat p521.ONE.val = 1 by unfold p521.ONE; rfl] at hu
  step with encode_spec u (by rw [hu]; exact n521_prime.one_lt) v hv as ⟨one, h1⟩
  rw [hu, Nat.cast_one] at h1
  simp only [lift, bind_ok]
  have hl : (Array.repeat 16#usize one).to_slice.len = 16#usize := by scalar_tac
  rw [hl]
  step with table h1 hx as ⟨t, ht⟩
  simp only [core.iter.traits.iterator.Iterator.rev.trait_default, core.iter.traits.iterator.Iterator.rev.default, bind_ok]
  rw [← vgNist.pow_sub_two_eq_inv (by unfold n521; decide) a]
  apply exponent ht
  rw [show prefixN 144 = 0 by unfold prefixN n521; decide, pow_zero]
  exact h1

end rind.armv7.nist.P521
