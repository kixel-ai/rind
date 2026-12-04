import Rind.Aarch64.MlDsaRoutines
import Rind.Aarch64.MlKemCoding
import Rind.MlDsaCoding

/-!
# ML-DSA's packings on aarch64

The Rust that packs and unpacks ML-DSA's polynomials, against FIPS 204's
encodings (`Rind.MlDsaCoding`):

* `unpack_t1_spec`: `unpack_t1` reads each 10-bit field of `t1`'s encoding,
  `SimpleBitUnpack(·, 2^10 - 1)`'s coefficient.
-/

open Aeneas Aeneas.Std Result VG.Spec.MlDsa rind.spec rind.spec.mldsa

namespace rind.aarch64

namespace MlDsaPack

open MlKemCoding MlDsaRoutines

/-! ## Bytes and fields -/

/-- An `i32` whose bits, as a number, are below `2 ^ 31` holds that number. -/
theorem i32_val_of_lt (x : I32) (h : x.bv.toNat < 2 ^ 31) : x.val = x.bv.toNat := by
  show x.bv.toInt = _
  exact BitVec.toInt_eq_toNat_of_lt (by omega)

/-- `m` bytes of a little-endian number from byte `s` are the number those
bytes encode. -/
theorem leNat_chunk (l : List U8) (s m : ℕ) :
    leNat l / 2 ^ (8 * s) % 2 ^ (8 * m) = leNat ((l.drop s).take m) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, leNat_testBit, leNat_testBit]
  by_cases ht : t < 8 * m
  · simp only [ht, decide_true, Bool.true_and]
    rw [show (t + 8 * s) / 8 = s + t / 8 by omega, show (t + 8 * s) % 8 = t % 8 by omega,
      List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_take,
      List.getElem?_drop, ite_eq_left (show t / 8 < m by omega)]
  · simp only [ht, decide_false, Bool.false_and]
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_take, ite_eq_right (show ¬ t / 8 < m by omega),
      Option.getD_none]
    exact (Nat.zero_testBit _).symm

/-- A concatenation's number is the high part's, shifted past the low part,
plus the low part's. -/
theorem toNat_append {m n : ℕ} (x : BitVec m) (y : BitVec n) :
    (x ++ y).toNat = x.toNat * 2 ^ n + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

/-- Five bytes, as the 40-bit number they encode little-endian. -/
theorem leNat_five (b0 b1 b2 b3 b4 : U8) :
    leNat [b0, b1, b2, b3, b4] = (b4.bv ++ b3.bv ++ b2.bv ++ b1.bv ++ b0.bv).toNat := by
  simp only [leNat, List.map_cons, List.map_nil, Nat.ofDigits_cons, Nat.ofDigits_nil, toNat_append]
  simp only [UScalar.val]
  ring

/-- A `w`-bit field from bit `s` of a `c`-bit chunk from bit `o`. -/
theorem field_chunk (x o s w c : ℕ) (h : s + w ≤ c) :
    x / 2 ^ o % 2 ^ c / 2 ^ s % 2 ^ w = x / 2 ^ (o + s) % 2 ^ w := by
  apply Nat.eq_of_testBit_eq
  intro t
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases ht : t < w
  · simp [ht, show t + s < c by omega, Nat.add_assoc, Nat.add_comm s o]
  · simp [ht]

/-- The `w`-bit field of a 40-bit chunk from bit `s`, widened to 32 bits. -/
theorem extract_toNat (x : BitVec 40) (s w : ℕ) (hw : w ≤ 31) :
    ((x.extractLsb' s w).setWidth 32).toNat = x.toNat / 2 ^ s % 2 ^ w := by
  rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
      (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-! ## `t1` -/

/-- `unpack_t1`'s four 10-bit fields of five bytes. -/
theorem t1_fields (b0 b1 b2 b3 b4 : BitVec 8) :
    ((b0.setWidth 32 ||| b1.setWidth 32 <<< 8) &&& 1023#32) =
        ((b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' 0 10).setWidth 32 ∧
      (((b1.setWidth 32).sshiftRight 2 ||| b2.setWidth 32 <<< 6) &&& 1023#32) =
        ((b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' 10 10).setWidth 32 ∧
      (((b2.setWidth 32).sshiftRight 4 ||| b3.setWidth 32 <<< 4) &&& 1023#32) =
        ((b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' 20 10).setWidth 32 ∧
      (((b3.setWidth 32).sshiftRight 6 ||| b4.setWidth 32 <<< 2) &&& 1023#32) =
        ((b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' 30 10).setWidth 32 := by
  bv_decide

/-- Five bytes of `l` from byte `s`. -/
theorem take_five (l : List U8) (s : ℕ) (b0 b1 b2 b3 b4 : U8) (h : s + 5 ≤ l.length)
    (h0 : l[s]! = b0) (h1 : l[s + 1]! = b1) (h2 : l[s + 2]! = b2) (h3 : l[s + 3]! = b3)
    (h4 : l[s + 4]! = b4) : (l.drop s).take 5 = [b0, b1, b2, b3, b4] := by
  apply List.ext_getElem (by simp; omega)
  intro j hj _
  have hj5 : j < 5 := by simp at hj; omega
  rw [List.getElem_take, List.getElem_drop, ← getElem!_pos l (s + j) (by omega)]
  interval_cases j <;> simp_all

/-- `unpack_t1`'s loop writes coefficient `p` as the 10 bits of `a`'s number
from bit `10 p`. -/
theorem unpack_t1_loop_spec (a : Slice U8) (ha : 320 ≤ a.length) (iter : core.ops.range.Range Usize)
    (r : low.generic.mldsa_poly.MldsaPoly) (he : iter.end.val = 64) (hs : iter.start.val = 0) :
    mid.mldsa.unpack_t1_loop iter a r ⦃ r' => ∀ p < 256,
      (r'.val[p]!).val = ((leNat a.val / 2 ^ (10 * p) % 2 ^ 10 : ℕ) : ℤ) ⦄ := by
  unfold mid.mldsa.unpack_t1_loop
  apply WP.spec_mono (range_loop 64 (fun i (r : low.generic.mldsa_poly.MldsaPoly) =>
    ∀ p < 4 * i, (r.val[p]!).val = ((leNat a.val / 2 ^ (10 * p) % 2 ^ 10 : ℕ) : ℤ)) _ _ iter r he
    (by omega) (by rw [hs]; intro p hp; omega))
  · intro r' hr' p hp
    exact hr' p (by omega)
  · intro it r he hs hinv
    unfold mid.mldsa.unpack_t1_loop.body
    step as ⟨o', it1, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only [I32.Insts.CoreConvertFromU8.from, bind_ok]
      step*
      have hlen : a.val.length = a.length := rfl
      have hX : (i14.bv ++ i11.bv ++ i8.bv ++ i5.bv ++ i2.bv).toNat =
          leNat a.val / 2 ^ (40 * it.start.val) % 2 ^ 40 := by
        rw [← leNat_five, show 40 * it.start.val = 8 * (5 * it.start.val) by ring,
          show (2 : ℕ) ^ 40 = 2 ^ (8 * 5) by norm_num, leNat_chunk]
        refine congrArg leNat (take_five _ _ _ _ _ _ _ (by omega) ?_ ?_ ?_ ?_ ?_).symm
        · rw [i2_post, getElem!_pos a.val _ (by omega)]; simp [i1_post]
        · rw [i5_post, getElem!_pos a.val _ (by omega)]; simp [i4_post, i1_post]
        · rw [i8_post, getElem!_pos a.val _ (by omega)]; simp [i7_post, i1_post]
        · rw [i11_post, getElem!_pos a.val _ (by omega)]; simp [i10_post, i1_post]
        · rw [i14_post, getElem!_pos a.val _ (by omega)]; simp [i13_post, i1_post]
      obtain ⟨f0, f1, f2, f3⟩ := t1_fields i2.bv i5.bv i8.bv i11.bv i14.bv
      have field : ∀ (x : I32) (s : ℕ), s + 10 ≤ 40 →
          x.bv = ((i14.bv ++ i11.bv ++ i8.bv ++ i5.bv ++ i2.bv).extractLsb' s 10).setWidth 32 →
          x.val = ((leNat a.val / 2 ^ (10 * (4 * it.start.val) + s) % 2 ^ 10 : ℕ) : ℤ) := by
        intro x s hs hx
        have hn := extract_toNat (i14.bv ++ i11.bv ++ i8.bv ++ i5.bv ++ i2.bv) s 10 (by norm_num)
        rw [← hx] at hn
        rw [i32_val_of_lt x (by rw [hn]; exact lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num)),
          hn, hX, field_chunk _ _ _ _ _ hs, show 10 * (4 * it.start.val) = 40 * it.start.val by ring]
      have v0 := field i21 0 (by norm_num) (by
        simp only [i21_post1, i19_post1, i18_post1, i16_post, i17_post]
        exact f0)
      have v1 := field i27 10 (by norm_num) (by
        simp only [i27_post1, i25_post1, i22_post1, i24_post1, i17_post, i23_post]
        exact f1)
      have v2 := field i33 20 (by norm_num) (by
        simp only [i33_post1, i31_post1, i28_post1, i30_post1, i23_post, i29_post]
        exact f2)
      have v3 := field i39 30 (by norm_num) (by
        simp only [i39_post1, i37_post1, i34_post1, i36_post1, i29_post, i35_post]
        exact f3)
      refine ⟨by rw [he1]; exact he, hst, by omega, fun p hp => ?_⟩
      rw [hst] at hp
      rw [a4_post, a3_post, a2_post, a1_post]
      simp only [Std.Array.set_val_eq]
      have hr : r.val.length = 256 := r.property
      have e20 : i20.val = 4 * it.start.val := i20_post
      have e26 : i26.val = 4 * it.start.val + 1 := by rw [i26_post, e20]
      have e32 : i32.val = 4 * it.start.val + 2 := by rw [i32_post, e20]
      have e38 : i38.val = 4 * it.start.val + 3 := by rw [i38_post, e20]
      rw [e20, e26, e32, e38]
      by_cases h3 : p = 4 * it.start.val + 3
      · subst h3
        rw [getElem!_set_self _ _ _ (by simp; omega), v3]
        congr 3
      rw [getElem!_set_ne _ _ _ _ (Ne.symm h3)]
      by_cases h2 : p = 4 * it.start.val + 2
      · subst h2
        rw [getElem!_set_self _ _ _ (by simp; omega), v2]
        congr 3
      rw [getElem!_set_ne _ _ _ _ (Ne.symm h2)]
      by_cases h1 : p = 4 * it.start.val + 1
      · subst h1
        rw [getElem!_set_self _ _ _ (by simp; omega), v1]
        congr 3
      rw [getElem!_set_ne _ _ _ _ (Ne.symm h1)]
      by_cases h0 : p = 4 * it.start.val
      · subst h0
        rw [getElem!_set_self _ _ _ (by simp; omega), v0, add_zero]
      rw [getElem!_set_ne _ _ _ _ (Ne.symm h0)]
      exact hinv p (by omega)
    · obtain ⟨rfl, hst⟩ := ho
      simp only [WP.spec_ok]
      have : it.start.val = 64 := by omega
      rw [this] at hinv
      exact hinv

theorem unpack_t1_spec (a : Slice U8) (ha : 320 ≤ a.length) :
    mid.mldsa.unpack_t1 a ⦃ r => ∀ p < 256,
      (r.val[p]!).val = ((leNat a.val / 2 ^ (10 * p) % 2 ^ 10 : ℕ) : ℤ) ⦄ := by
  unfold mid.mldsa.unpack_t1
  simp only [mid.mldsa.N]
  step*
  exact unpack_t1_loop_spec a ha _ _ (by simp [*]) rfl

/-- `t1_hat`'s loop scales each coefficient by `2 ^ d`. -/
theorem t1_hat_loop_spec (iter : core.ops.range.Range Usize) (t1 : low.generic.mldsa_poly.MldsaPoly)
    (he : iter.end.val = 256) (hs : iter.start.val = 0)
    (hb : ∀ p < 256, 0 ≤ (t1.val[p]!).val ∧ (t1.val[p]!).val < 2 ^ 10) :
    mid.mldsa.t1_hat_loop iter t1 ⦃ r => ∀ p < 256, (r.val[p]!).val = (t1.val[p]!).val * 2 ^ 13 ⦄ := by
  unfold mid.mldsa.t1_hat_loop
  apply WP.spec_mono (range_loop 256 (fun i (r : low.generic.mldsa_poly.MldsaPoly) =>
    (∀ p < i, (r.val[p]!).val = (t1.val[p]!).val * 2 ^ 13) ∧ ∀ p, i ≤ p → p < 256 → r.val[p]! = t1.val[p]!)
    _ _ iter t1 he (by omega) ⟨by rw [hs]; intro p hp; omega, fun p _ _ => rfl⟩)
  · intro r' hr' p hp
    exact hr'.1 p hp
  · intro it r he hs hinv
    unfold mid.mldsa.t1_hat_loop.body
    step as ⟨o', it1, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only [mid.mldsa.D]
      have hlen : r.val.length = 256 := r.property
      have hrj : r.val[it.start.val]! = t1.val[it.start.val]! := hinv.2 _ le_rfl (by omega)
      step*
      have hi : i.val = (t1.val[it.start.val]!).val := by
        rw [i_post, ← getElem!_pos r.val _ (by omega), hrj]
      have hi1 : i1.val = (t1.val[it.start.val]!).val * 2 ^ 13 := by
        have := hb it.start.val (by omega)
        rw [i1_post, Int.shiftLeft_eq, hi, show I32.size = 2 ^ 32 by simp [I32.size, I32.numBits]]
        apply Int.bmod_eq_of_le <;> push_cast <;> omega
      refine ⟨by rw [he1]; exact he, hst, by omega, ?_, ?_⟩
      · intro p hp
        rw [hst] at hp
        rw [a_post, Std.Array.set_val_eq]
        by_cases hpj : p = it.start.val
        · subst hpj
          rw [getElem!_set_self _ _ _ (by omega), hi1]
        · rw [getElem!_set_ne _ _ _ _ (Ne.symm hpj)]
          exact hinv.1 p (by omega)
      · intro p hp hp'
        rw [hst] at hp
        rw [a_post, Std.Array.set_val_eq, getElem!_set_ne _ _ _ _ (by omega)]
        exact hinv.2 p (by omega) hp'
    · obtain ⟨rfl, hst⟩ := ho
      simp only [WP.spec_ok]
      have : it.start.val = 256 := by omega
      rw [this] at hinv
      exact hinv

theorem bitlen_t1Max : bitlen t1Max = 10 := by decide +kernel

/-- `t1_hat` is FIPS 204's `NTT` of `t1 * 2 ^ d`, for `t1` the
`SimpleBitUnpack` of `packed` (Algorithm 23), and leaves its coefficients at
most `75423752` in magnitude. -/
theorem t1_hat_spec (packed : Slice U8) (h : packed.length = 320) :
    mid.mldsa.t1_hat packed ⦃ r =>
      toPoly r = ntt ((simpleBitUnpack (bv packed.val) t1Max).map fun c => ofInt (c * 2 ^ d : ℕ)) ∧
      ∀ i < 256, |(r.val[i]!).val| ≤ 75423752 ⦄ := by
  unfold mid.mldsa.t1_hat
  step with unpack_t1_spec packed (by omega) as ⟨t1, ht1⟩
  have hb : ∀ p < 256, 0 ≤ (t1.val[p]!).val ∧ (t1.val[p]!).val < 2 ^ 10 := by
    intro p hp
    rw [ht1 p hp]
    exact ⟨by positivity, by exact_mod_cast Nat.mod_lt _ (by norm_num)⟩
  simp only [mid.mldsa.N]
  step with t1_hat_loop_spec { start := 0#usize, «end» := 256#usize } t1 rfl rfl hb as ⟨t11, ht11⟩
  have hb11 : ∀ i < 256, |(t11.val[i]!).val| ≤ 8380416 := by
    intro i hi
    have := hb i hi
    rw [ht11 i hi, abs_of_nonneg (by omega)]
    omega
  step with mldsa_ntt_spec t11 hb11 as ⟨r, hr, hbr⟩
  refine ⟨?_, hbr⟩
  rw [hr]
  refine congrArg ntt (Vector.ext fun i hi => ?_)
  rw [← getElem!_pos (toPoly t11) i hi, toPoly_get t11 i hi, ht11 i hi, ht1 i hi,
    ← getElem!_pos _ i hi, Vector.getElem!_map_eq _ _ _ hi, bv,
    simpleBitUnpack_leNat _ _ _ (by simpa using hi), bitlen_t1Max, Nat.mul_comm i 10]
  push_cast
  rfl

end MlDsaPack

end rind.aarch64
