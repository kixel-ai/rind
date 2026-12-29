module
public import Rind.MlKemPacking
public section
open Aeneas Aeneas.Std

/-! # ML-DSA's signed coefficients from s2n-bignum's packed words -/

namespace rind.spec.s2n.mldsa

-- Prove the signed subtraction once, without reducing the concrete word widths.
private theorem unpack_signed (w c x : ℕ) (y : BitVec 32) (hw : 2 ^ w ≤ 2 ^ 31)
    (hc : c < 2 ^ 31) (hx : x < 2 ^ w)
    (hd : y.toNat % 2 ^ 32 = (BitVec.ofNat 32 c - (BitVec.ofNat w x).setWidth 32).toNat % 2 ^ 32) :
    y.toInt = (c : ℤ) - x := by
  have hb := y.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at hd
  rw [BitVec.toInt_eq_toNat_cond]
  split_ifs <;> omega

/-- Both NEON and AVX2 unpack 256 words and subtract each from the bias.
Keep the word width symbolic while proving the coefficient equality. -/
theorem unpack_coeff (w c : ℕ) (hw : 0 < w) (hw' : 2 ^ w ≤ 2 ^ 31) (hc : c < 2 ^ 31)
    (b : List U8) (hb : 8 * b.length ≤ w * 256) (r : Std.Array I32 256#usize)
    (h : ∀ l : List (BitVec w), l.length = 256 → leNat b = numOfWords w (l.map (·.toNat)) →
      numOfWords 32 (r.val.map (·.bv.toNat)) =
        numOfWords 32 ((l.map (fun x => BitVec.ofNat 32 c - x.setWidth 32)).map (·.toNat)))
    (i : ℕ) (hi : i < 256) :
    (r.val[i]!).val = (c : ℤ) - ((leNat b / 2 ^ (w * i) % 2 ^ w : ℕ) : ℤ) := by
  have he := h ((wordsOfNum w 256 (leNat b)).map (BitVec.ofNat w))
    (by simp [wordsOfNum])
    (by rw [map_toNat_ofNat_wordsOfNum]; exact leNat_eq_numOfWords _ w 256 hw hb)
  have hd := numOfWords_eq_digit he i
  rw [getElem!_map_of_lt _ _ (by simp; omega),
    getElem!_map_of_lt _ _ (by simp [wordsOfNum]; omega),
    getElem!_map_of_lt _ _ (by simp [wordsOfNum]; omega),
    getElem!_map_of_lt _ _ (by simp [wordsOfNum]; omega),
    wordsOfNum_getElem! _ _ _ hi] at hd
  exact unpack_signed w c _ (r.val[i]!).bv hw' hc (Nat.mod_lt _ (by positivity)) hd

end rind.spec.s2n.mldsa
