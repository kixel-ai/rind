module
public import Rind.Armv7.Nist.Sub
public import Rind.Armv7.Nist.Order
public import Rind.ArrayFromFn
public import Rind.Bytes
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! The 64-bit words in P-256's interface and the 32-bit limbs inside it
encode the same little-endian number. -/

namespace rind.armv7.nist
open low.generic.limb32

abbrev Words := Std.Array U64 4#usize

theorem wordsNat_P : wordsNat p256.P.val = p256 := by
  unfold p256.P
  rfl

private theorem bits_eq : UScalar.cast .Usize core.num.U32.BITS = 32#usize := by
  apply UScalar.eq_of_val_eq
  simp

private theorem pairs (x : Limbs) (y : Words)
    (h : ∀ i < 4, x.val[2 * i]!.val + 2 ^ 32 * x.val[2 * i + 1]!.val = y.val[i]!.val) :
    eval256 x = wordsNat y.val := by
  have expand (l : List U32) (hl : l.length = 8) :
      words32Nat l = l[0]!.val + 2^32 * (l[1]!.val + 2^32 * (l[2]!.val + 2^32 * (l[3]!.val +
        2^32 * (l[4]!.val + 2^32 * (l[5]!.val + 2^32 * (l[6]!.val + 2^32 * l[7]!.val)))))) := by
    match l, hl with
    | [a,b,c,d,e,f,g,h], _ => simp [words32Nat, Nat.ofDigits]
  change words32Nat x.val = _
  rw [expand _ x.property, wordsNat_four _ y.property, ← h 0 (by decide),
    ← h 1 (by decide), ← h 2 (by decide), ← h 3 (by decide)]
  norm_num
  ring

@[step]
theorem split_spec (x : Words) :
    p256.split x ⦃ r => eval256 r = wordsNat x.val ⦄ := by
  unfold p256.split
  apply WP.spec_mono (rind.from_fn_spec 8#usize 8 rfl
    p256.split.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32 x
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
    simp only [p256.split.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut, limbs_eq,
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
private def packed (x : Limbs) (n k : Nat) : Nat :=
  (if 2 * k < n then x.val[2 * k]!.val else 0) +
  (if 2 * k + 1 < n then 2 ^ 32 * x.val[2 * k + 1]!.val else 0)

private theorem pack_next (x : Limbs) (n : Nat) :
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
theorem join_spec (x : Limbs) : p256.join x ⦃ r => wordsNat r.val = eval256 x ⦄ := by
  unfold p256.join
  simp only [lift, bind_ok, core.slice.Slice.iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, p256.join_loop]
  apply loop.spec_decr_nat (fun q => 8 - q.1.count.val)
    (fun q => q.1.iter.slice.val = x.val ∧ q.1.iter.i = q.1.count.val ∧ q.1.count.val ≤ 8 ∧
      ∀ k < 4, q.2.val[k]!.val = packed x q.1.count.val k)
  · rintro ⟨it, a⟩ ⟨hv, hj, hk, hp⟩
    simp only at hv hj hk hp ⊢
    unfold p256.join_loop.body
    simp only [core.iter.adapters.enumerate.IteratorEnumerate.next, core.slice.iter.IteratorSliceIter.next]
    have hl : it.iter.slice.len.val = 8 := by simp [Slice.len, hv]
    split
    · rename_i hlt
      have hk' : it.count.val < 8 := by omega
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
    · rw [show it.count.val = 8 by omega] at hp
      simp [WP.spec_ok]
      apply Eq.symm
      apply pairs
      intro i hi
      rw [hp i hi, packed, ite_eq_left (by omega), ite_eq_left (by omega)]
  · refine ⟨by simp, rfl, by simp, ?_⟩
    intro i hi
    interval_cases i <;> rfl

@[step]
theorem bignum_mod_n256_spec (z x : Words) :
    p256.bignum_mod_n256 z x ⦃ r => wordsNat r.val = wordsNat x.val % n256 ⦄ := by
  unfold p256.bignum_mod_n256
  step as ⟨a, ha⟩
  step as ⟨n, hn⟩
  rw [wordsNat_N] at hn
  have h : eval256 a < 2 * eval256 n := by rw [hn]; exact (eval256_lt a).trans (by unfold n256; decide)
  step with reduce_spec a n h as ⟨b, hb⟩
  step as ⟨r, hr⟩
  rw [hr, hb, ha, hn]

@[step]
theorem bignum_tomont_p256_spec (z x : Words) :
    p256.bignum_tomont_p256 z x ⦃ r => wordsNat r.val = 2 ^ 256 * wordsNat x.val % p256 ⦄ := by
  unfold p256.bignum_tomont_p256
  step as ⟨a, ha⟩
  step as ⟨m, hm⟩
  rw [wordsNat_P] at hm
  have h : eval256 a < 2 * eval256 m := by rw [hm]; exact (eval256_lt a).trans (by unfold p256; decide)
  step with reduce_spec a m h as ⟨b, hb⟩
  rw [ha, hm] at hb
  step with fe_to_mont_spec b (by rw [hb]; exact Nat.mod_lt _ (by unfold p256; decide)) as ⟨c, hc⟩
  step as ⟨r, hr⟩
  rw [hr, hc, hb, Nat.mul_mod_mod]

@[step]
theorem bignum_demont_p256_spec (z x : Words) (hx : wordsNat x.val < p256) :
    p256.bignum_demont_p256 z x ⦃ r => wordsNat r.val = p256RInv * wordsNat x.val % p256 ⦄ := by
  unfold p256.bignum_demont_p256 p256.fe
  step as ⟨a, ha⟩
  step with fe_from_mont_spec a (ha ▸ hx) as ⟨b, hb⟩
  step as ⟨r, hr⟩
  rw [hr, hb, ha]

@[step]
theorem bignum_neg_p256_spec (z x : Words) (hx : wordsNat x.val < p256) :
    p256.bignum_neg_p256 z x ⦃ r => wordsNat r.val = (p256 - wordsNat x.val) % p256 ⦄ := by
  unfold p256.bignum_neg_p256 p256.fe
  step as ⟨a, ha⟩
  step with fe_opp_spec a (ha ▸ hx) as ⟨b, hb⟩
  step as ⟨r, hr⟩
  rw [hr, hb, ha]

@[step]
theorem bignum_add_p256_spec (z x y : Words) (hx : wordsNat x.val < p256) (hy : wordsNat y.val < p256) :
    p256.bignum_add_p256 z x y ⦃ r => wordsNat r.val = (wordsNat x.val + wordsNat y.val) % p256 ⦄ := by
  unfold p256.bignum_add_p256 p256.fe
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step with fe_add_spec a b (ha ▸ hx) (hb ▸ hy) as ⟨c, hc⟩
  step as ⟨r, hr⟩
  rw [hr, hc, ha, hb]

end rind.armv7.nist
