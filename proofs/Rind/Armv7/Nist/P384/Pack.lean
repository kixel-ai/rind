module
public import Rind.Armv7.Nist.P384.Sub
public import Rind.Armv7.Nist.P384.Order
public import Rind.ArrayFromFn
public import Rind.Bytes
public import Mathlib.Tactic.IntervalCases
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! The 64-bit words in P-384's interface and the 32-bit limbs inside it
encode the same little-endian number. -/

namespace rind.armv7.nist.P384
set_option exponentiation.threshold 768
open low.generic.limb32

abbrev Words := Std.Array U64 6#usize

theorem wordsNat_P : wordsNat p384.P.val = p384 := by
  unfold p384.P
  rfl

private theorem bits_eq : UScalar.cast .Usize core.num.U32.BITS = 32#usize := by
  apply UScalar.eq_of_val_eq
  simp

private theorem pairs (x : Limbs384) (y : Words)
    (h : ∀ i < 6, x.val[2 * i]!.val + 2 ^ 32 * x.val[2 * i + 1]!.val = y.val[i]!.val) :
    eval384 x = wordsNat y.val := by
  exact word_pairs x.val y.val (by simp) (by simpa using h)

@[step]
theorem split_spec (x : Words) :
    p384.split x ⦃ r => eval384 r = wordsNat x.val ⦄ := by
  unfold p384.split
  apply WP.spec_mono (rind.from_fn_spec 12#usize 12 rfl
    p384.split.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32 x
    (fun k v => v.val = x.val[k / 2]!.val / 2 ^ (32 * k % 64) % 2 ^ 32) ?_)
  · intro r hr
    apply pairs
    intro i hi
    have h : x.val[i]!.val < 2 ^ 64 := x.val[i]!.hBounds
    rw [hr _ (by omega), hr _ (by omega), show 2 * i / 2 = i by omega,
      show (2 * i + 1) / 2 = i by omega, show 32 * (2 * i) % 64 = 0 by omega,
      show 32 * (2 * i + 1) % 64 = 32 by omega]
    omega
  · intro i hi
    simp only [p384.split.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut, limbs_eq,
      bits_eq, lift, bind_ok]
    step as ⟨a, ha⟩
    step as ⟨j, hj⟩
    step as ⟨w, hw⟩
    step as ⟨b, hb⟩
    step as ⟨k, hk⟩
    step as ⟨v, hv, _⟩
    have hj' : j.val = i.val / 2 := by omega
    simp only [UScalar.cast_val_eq, UScalarTy.numBits, hv, Nat.shiftRight_eq_div_pow,
      hw, ← getElem!_pos, hj', hk, hb]

-- At most the low half of a word has been written when its next limb
-- arrives. Thus the OR in join adds two disjoint parts.
private def packed (x : Limbs384) (n k : Nat) : Nat :=
  (if 2 * k < n then x.val[2 * k]!.val else 0) +
  (if 2 * k + 1 < n then 2 ^ 32 * x.val[2 * k + 1]!.val else 0)

private theorem pack_next (x : Limbs384) (n : Nat) :
    packed x n (n / 2) ||| ((x.val[n]!.val <<< (32 * n % 64)) % 2 ^ 64) =
      packed x (n + 1) (n / 2) := by
  have h : x.val[n]!.val < 2 ^ 32 := x.val[n]!.hBounds
  unfold packed
  rcases (show 2 * (n / 2) = n ∨ 2 * (n / 2) + 1 = n by omega) with he | ho
  · rw [show 32 * n % 64 = 0 by omega, Nat.shiftLeft_zero, Nat.mod_eq_of_lt (by omega), he]
    simp
  · have hlo : x.val[2 * (n / 2)]!.val < 2 ^ 32 := x.val[2 * (n / 2)]!.hBounds
    have hhi : x.val[n]!.val <<< 32 < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; omega
    rw [show 32 * n % 64 = 32 by omega, Nat.mod_eq_of_lt hhi, ho, ite_eq_left (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega), add_zero, Nat.or_comm,
      ← Nat.shiftLeft_add_eq_or_of_lt hlo, Nat.shiftLeft_eq, Nat.add_comm, Nat.mul_comm x.val[n]!.val]

@[step]
theorem join_spec (x : Limbs384) : p384.join x ⦃ r => wordsNat r.val = eval384 x ⦄ := by
  unfold p384.join
  simp only [lift, bind_ok, core.slice.Slice.iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, p384.join_loop]
  apply loop.spec_decr_nat (fun q => 12 - q.1.count.val)
    (fun q => q.1.iter.slice.val = x.val ∧ q.1.iter.i = q.1.count.val ∧ q.1.count.val ≤ 12 ∧
      ∀ k < 6, q.2.val[k]!.val = packed x q.1.count.val k)
  · rintro ⟨it, a⟩ ⟨hv, hj, hk, hp⟩
    simp only at hv hj hk hp ⊢
    unfold p384.join_loop.body
    simp only [core.iter.adapters.enumerate.IteratorEnumerate.next, core.slice.iter.IteratorSliceIter.next]
    have hl : it.iter.slice.len.val = 12 := by simp [Slice.len, hv]
    split
    · rename_i hlt
      have hk' : it.count.val < 12 := by omega
      step as ⟨next, hn⟩
      simp only [limbs_eq, bits_eq, lift, bind_ok]
      step as ⟨b, hb⟩
      step as ⟨k, hkv⟩
      step as ⟨u, hu, _⟩
      step as ⟨m, hm⟩
      step as ⟨j, hjv⟩
      step as ⟨v, hval⟩
      step as ⟨r, hr⟩
      have hget : it.iter.slice[it.iter.i] = x.val[it.count.val]! := by
        rw [getElem!_pos x.val it.count.val (by simp; omega)]
        change it.iter.slice.val[it.iter.i] = _
        simp only [hv, hj]
      have hj' : j.val = it.count.val / 2 := by omega
      refine ⟨hv, by omega, by omega, ?_, by omega⟩
      intro l hlt'
      rw [hn, hr, Std.Array.set_val_eq, getElem!_pos _ l (by simp; omega), List.getElem_set]
      split
      · rename_i he
        subst l
        rw [UScalar.val_or, hval, ← getElem!_pos, hp _ (by omega), hu, hget,
          core.convert.num.FromU64U32.from_val_eq, hj', hkv, hb]
        simpa only [show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits]] using pack_next x it.count.val
      · rw [← getElem!_pos, hp _ hlt']
        unfold packed
        split_ifs <;> first | rfl | omega
    · rw [show it.count.val = 12 by omega] at hp
      simp [WP.spec_ok]
      apply Eq.symm
      apply pairs
      intro i hi
      rw [hp i hi, packed, ite_eq_left (by omega), ite_eq_left (by omega)]
  · refine ⟨by simp, rfl, by simp, ?_⟩
    intro i hi
    interval_cases i <;> rfl

@[step]
theorem bignum_mod_n384_spec (z x : Words) :
    p384.bignum_mod_n384 z x ⦃ r => wordsNat r.val = wordsNat x.val % n384 ⦄ := by
  unfold p384.bignum_mod_n384
  step as ⟨a, ha⟩
  step as ⟨n, hn⟩
  rw [wordsNat_N] at hn
  have h : eval384 a < 2 * eval384 n := by rw [hn]; exact (eval384_lt a).trans (by unfold n384; decide)
  step with reduce_spec a n h as ⟨b, hb⟩
  step as ⟨r, hr⟩
  rw [hr, hb, ha, hn]

@[step]
theorem bignum_tomont_p384_spec (z x : Words) :
    p384.bignum_tomont_p384 z x ⦃ r => wordsNat r.val = 2 ^ 384 * wordsNat x.val % p384 ⦄ := by
  unfold p384.bignum_tomont_p384
  step as ⟨a, ha⟩
  step as ⟨m, hm⟩
  rw [wordsNat_P] at hm
  have h : eval384 a < 2 * eval384 m := by rw [hm]; exact (eval384_lt a).trans (by unfold p384; decide)
  step with reduce_spec a m h as ⟨b, hb⟩
  rw [ha, hm] at hb
  step with fe_to_mont_spec b (by rw [hb]; exact Nat.mod_lt _ (by unfold p384; decide)) as ⟨c, hc⟩
  step as ⟨r, hr⟩
  rw [hr, hc, hb, Nat.mul_mod_mod]

@[step]
theorem bignum_demont_p384_spec (z x : Words) (hx : wordsNat x.val < p384) :
    p384.bignum_demont_p384 z x ⦃ r => wordsNat r.val = p384RInv * wordsNat x.val % p384 ⦄ := by
  unfold p384.bignum_demont_p384 p384.fe
  step as ⟨a, ha⟩
  step with fiat_p384_from_montgomery_spec _ a (ha ▸ hx) as ⟨b, hlt, he⟩
  have hb := decode_p384 _ _ hlt he
  step as ⟨r, hr⟩
  rw [hr, hb, ha]

@[step]
theorem bignum_neg_p384_spec (z x : Words) (hx : wordsNat x.val < p384) :
    p384.bignum_neg_p384 z x ⦃ r => wordsNat r.val = (p384 - wordsNat x.val) % p384 ⦄ := by
  unfold p384.bignum_neg_p384 p384.fe
  step as ⟨a, ha⟩
  step with fiat_p384_opp_spec _ a (ha ▸ hx) as ⟨b, hb⟩
  step as ⟨r, hr⟩
  rw [hr, hb, ha]

@[step]
theorem bignum_add_p384_spec (z x y : Words) (hx : wordsNat x.val < p384) (hy : wordsNat y.val < p384) :
    p384.bignum_add_p384 z x y ⦃ r => wordsNat r.val = (wordsNat x.val + wordsNat y.val) % p384 ⦄ := by
  unfold p384.bignum_add_p384 p384.fe
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step with fe_add_spec a b (ha ▸ hx) (hb ▸ hy) as ⟨c, hc⟩
  step as ⟨r, hr⟩
  rw [hr, hc, ha, hb]

end rind.armv7.nist.P384
