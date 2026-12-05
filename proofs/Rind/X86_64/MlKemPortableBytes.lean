import Rind.X86_64.MlKemPortableMul

open Aeneas Aeneas.Std Result Spec.MLKEM rind.spec.mlkem rind.spec.s2n

/-!
# The portable 12-bit packing and rejection sampling

`low::generic::mlkem_poly`'s `mlkem_tobytes` and `mlkem_rej_uniform_vartime`,
which x86_64 runs without AVX2.

* `mlkem_tobytes_spec`: FIPS 203's `ByteEncode_12`, of coefficients in `[0, q)`.
-/

namespace rind.x86_64.MlKemPortable

open low.generic.mlkem_poly MlKemCoding
open low.generic.mlkem (MlkemPoly)

/-- Two 12-bit words' bits are three bytes' bits, as `mlkem_tobytes` packs them. -/
theorem block_bits (c0 c1 : ℕ) (h0 : c0 < 4096) (h1 : c1 < 4096) (k : ℕ) (hk : k < 24) :
    (if k / 8 = 0 then c0 % 256 else if k / 8 = 1 then (c0 / 256 ||| c1 * 16 % 65536) % 256
      else c1 / 16 % 256).testBit (k % 8) =
    (if k / 12 = 0 then c0 else c1).testBit (k % 12) := by
  have e0 : ∀ b, 12 ≤ b → c0.testBit b = false := fun b hb =>
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h0 (by
      calc 4096 = 2 ^ 12 := rfl
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb))
  have e1 : ∀ b, 12 ≤ b → c1.testBit b = false := fun b hb =>
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h1 (by
      calc 4096 = 2 ^ 12 := rfl
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb))
  have m256 : ∀ x b, (x % 256).testBit b = (decide (b < 8) && x.testBit b) := fun x b => by
    rw [show (256 : ℕ) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow]
  have m65536 : ∀ x b, (x % 65536).testBit b = (decide (b < 16) && x.testBit b) := fun x b => by
    rw [show (65536 : ℕ) = 2 ^ 16 from rfl, Nat.testBit_mod_two_pow]
  have d256 : ∀ x b, (x / 256).testBit b = x.testBit (8 + b) := fun x b => by
    rw [show (256 : ℕ) = 2 ^ 8 from rfl, Nat.testBit_div_two_pow, add_comm]
  have d16 : ∀ x b, (x / 16).testBit b = x.testBit (4 + b) := fun x b => by
    rw [show (16 : ℕ) = 2 ^ 4 from rfl, Nat.testBit_div_two_pow, add_comm]
  have u16 : ∀ x b, (x * 16).testBit b = (decide (4 ≤ b) && x.testBit (b - 4)) := fun x b => by
    rw [show (16 : ℕ) = 2 ^ 4 from rfl, Nat.testBit_mul_two_pow]
  interval_cases k <;> simp only [m256, m65536, d256, d16, u16, Nat.testBit_or, Nat.reduceDiv,
    Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, reduceIte] <;>
    simp [m256, m65536, d256, d16, u16, Nat.testBit_or, e0, e1, -Nat.testBit_zero]

theorem bytes_set_get (r : Std.Array U8 384#usize) (i : Usize) (v : U8) (p : ℕ) (hi : i.val < 384) :
    (r.set i v).val[p]! = if p = i.val then v else r.val[p]! := by
  rw [Array.set_val_eq]
  split_ifs with h
  · subst h; exact getElem!_set_self _ _ _ (by simpa using hi)
  · exact getElem!_set_ne _ _ _ _ (Ne.symm h)

/-- Block `j` of `r` packs coefficients `2 * j` and `2 * j + 1` of `a`. -/
def Packed (a : MlkemPoly) (r : Std.Array U8 384#usize) (j : ℕ) : Prop :=
  ∀ k < 24, ((r.val[3 * j + k / 8]!).val).testBit (k % 8) =
    ((a.val[2 * j + k / 12]!).val.toNat).testBit (k % 12)

theorem tobytes_loop_spec (a : MlkemPoly) (ha : ∀ p < 256, 0 ≤ (a.val[p]!).val ∧ (a.val[p]!).val < 4096)
    (iter : core.ops.range.Range Usize) (r : Std.Array U8 384#usize) (he : iter.end.val = 128)
    (hs : iter.start.val = 0) :
    mlkem_tobytes_loop iter r a ⦃ r' => ∀ j < 128, Packed a r' j ⦄ := by
  unfold mlkem_tobytes_loop
  apply range_loop' 128 (fun i (s : Std.Array U8 384#usize × MlkemPoly) => s.2 = a ∧ ∀ j < i, Packed a s.1 j)
    (fun r' => ∀ j < 128, Packed a r' j) (fun (iter1, r1, a1) => mlkem_tobytes_loop.body iter1 r1 a1) ?_
    iter (r, a) he (by omega) ⟨rfl, by rw [hs]; intro q hq; omega⟩
  rintro it ⟨r, a'⟩ he hle ⟨rfl, hinv⟩
  unfold mlkem_tobytes_loop.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    simp only
    set i := it.start.val with hidef
    step*
    simp only at ha
    have e2 : i2 = a'.val[2 * i]! := by rw [i2_post, ← getElem!_pos, i1_post]
    have e4 : i4 = a'.val[2 * i + 1]! := by rw [i4_post, ← getElem!_pos, i3_post, i1_post]
    obtain ⟨h0l, h0h⟩ := ha (2 * i) (by omega)
    obtain ⟨h1l, h1h⟩ := ha (2 * i + 1) (by omega)
    rw [← e2] at h0l h0h
    rw [← e4] at h1l h1h
    obtain ⟨c0, hc0⟩ : ∃ c, i2.val.toNat = c := ⟨_, rfl⟩
    obtain ⟨c1, hc1⟩ : ∃ c, i4.val.toNat = c := ⟨_, rfl⟩
    have hc0b : c0 < 4096 := by omega
    have hc1b : c1 < 4096 := by omega
    have vt0 : t0.val = c0 := by
      rw [t0_post, IScalar.hcast_val_eq, Int.emod_eq_of_lt h0l (by simp only [UScalarTy.numBits]; omega), hc0]
    have vt1 : t1.val = c1 := by
      rw [t1_post, IScalar.hcast_val_eq, Int.emod_eq_of_lt h1l (by simp only [UScalarTy.numBits]; omega), hc1]
    have vi6 : i6.val = c0 % 256 := by rw [i6_post, UScalar.cast_val_eq, vt0]; rfl
    have vi7 : i7.val = c0 / 256 := by rw [i7_post, vt0, Nat.shiftRight_eq_div_pow]
    have vi8 : i8.val = c1 * 16 % 65536 := by rw [i8_post, vt1, Nat.shiftLeft_eq]; simp [U16.size, U16.numBits]
    have vi9 : i9.val = i7.val ||| i8.val := by simp only [UScalar.val, i9_post1, BitVec.toNat_or]
    have vi11 : i11.val = (c0 / 256 ||| c1 * 16 % 65536) % 256 := by
      rw [i11_post, UScalar.cast_val_eq, vi9, vi7, vi8]; rfl
    have vi12 : i12.val = c1 / 16 := by rw [i12_post, vt1, Nat.shiftRight_eq_div_pow]
    have vi14 : i14.val = c1 / 16 % 256 := by rw [i14_post, UScalar.cast_val_eq, vi12]; rfl
    have hget : ∀ p, a1.val[p]! = if p = 3 * i + 2 then i14 else if p = 3 * i + 1 then i11
        else if p = 3 * i then i6 else r.val[p]! := fun p => by
      rw [a1_post, bytes_set_get _ _ _ _ (by omega), r2_post, bytes_set_get _ _ _ _ (by omega), r1_post,
        bytes_set_get _ _ _ _ (by omega), i13_post, i10_post, i5_post]
    refine ⟨by rw [he1]; exact he, hst, by omega, fun j hj => ?_⟩
    rw [hst] at hj
    by_cases hji : j < i
    · intro k hk
      rw [hget, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact hinv j hji k hk
    · have : j = i := by omega
      subst this
      intro k hk
      have hL : (a1.val[3 * i + k / 8]!).val = (if k / 8 = 0 then c0 % 256 else if k / 8 = 1 then
          (c0 / 256 ||| c1 * 16 % 65536) % 256 else c1 / 16 % 256) := by
        rw [hget]
        rcases (by omega : k / 8 = 0 ∨ k / 8 = 1 ∨ k / 8 = 2) with h | h | h <;> simp [h, vi6, vi11, vi14]
      have hR : (a'.val[2 * i + k / 12]!).val.toNat = if k / 12 = 0 then c0 else c1 := by
        rcases (by omega : k / 12 = 0 ∨ k / 12 = 1) with h | h <;> simp [h, ← e2, ← e4, hc0, hc1]
      rw [hL, hR]
      exact block_bits c0 c1 hc0b hc1b k hk
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    intro q hq
    exact hinv q (by omega)

/-- `mlkem_tobytes` is FIPS 203's `ByteEncode_12`, of coefficients in `[0, q)`. -/
theorem mlkem_tobytes_spec (r : Std.Array U8 384#usize) (a : MlkemPoly) (F : Polynomial)
    (h : Holds 0 3328 256 a.val F) :
    mlkem_tobytes r a ⦃ r' => toVec (32 * 12) r'.val r'.property = ByteEncode 12 F ⦄ := by
  unfold mlkem_tobytes
  apply WP.spec_mono (tobytes_loop_spec a (fun p hp => ⟨(h p hp).1, by have := (h p hp).2.1; omega⟩) _ r rfl rfl)
  intro r' hr'
  have hl : ∀ p < 256, ((List.range 256).map fun p => (a.val[p]!).val.toNat)[p]! = (a.val[p]!).val.toNat :=
    fun p hp => by simp [hp]
  apply byteEncode12_of_words F ((List.range 256).map fun p => (a.val[p]!).val.toNat)
  · intro p hp
    obtain ⟨h0, h1, hF⟩ := h p hp
    rw [hl p hp, ← hF]
    have : ((a.val[p]!).val : Zq) = (((a.val[p]!).val.toNat : ℕ) : Zq) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (show _ < 3329 by omega)]
  · intro k hk
    rw [bit_toVec, numOfWords_testBit 12 (by norm_num), hl _ (by omega)]
    have := hr' (k / 24) (by omega) (k % 24) (by omega)
    rwa [show 3 * (k / 24) + k % 24 / 8 = k / 8 by omega, show k % 24 % 8 = k % 8 by omega,
      show 2 * (k / 24) + k % 24 / 12 = k / 12 by omega, show k % 24 % 12 = k % 12 by omega] at this

end rind.x86_64.MlKemPortable
