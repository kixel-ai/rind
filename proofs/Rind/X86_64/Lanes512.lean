module
public import Rind.X86_64.GhashClmul
public import Rind.SymCrypt.Clmul
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd Polynomial

/-!
# 512-bit vectors, lane by lane

A 512-bit vector is `ofLanes128` of four 128-bit lanes. The AVX-512 kernels
multiply each lane by a power of its own, so a pass's sixteen blocks, or a
tail's fewer, are GHASH's sum over the blocks, taken four lanes at a time.
-/

local notation "P" => Polynomial (ZMod 2)

set_option maxRecDepth 20000

namespace rind.x86_64
open rind.x86_64.aes

/-! ## Lanes -/

theorem lane128_ofLanes128 (f : Nat → BitVec 128) (j : Nat) (hj : j < 4) : lane128 (ofLanes128 f) j = f j := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [lane128, ofLanes128, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
    simp [hk, show ¬ 128 + k < 128 by omega, show ¬ 256 + k < 128 by omega, show ¬ 256 + k - 128 < 128 by omega,
      show ¬ 384 + k < 128 by omega, show ¬ 384 + k - 128 < 128 by omega, show ¬ 384 + k - 128 - 128 < 128 by omega,
      show 256 + k - 128 - 128 = k by omega, show 384 + k - 128 - 128 - 128 = k by omega,
      show 128 + k - 128 = k by omega]

theorem getLsbD_ofLanes128 (f : Nat → BitVec 128) (k : Nat) :
    (ofLanes128 f).getLsbD k = (decide (k < 512) && (f (k / 128)).getLsbD (k % 128)) := by
  simp only [ofLanes128, BitVec.getLsbD_append]
  by_cases h0 : k < 128
  · simp [h0, show k < 512 by omega, Nat.div_eq_of_lt h0, Nat.mod_eq_of_lt h0]
  by_cases h1 : k - 128 < 128
  · simp [h0, h1, show k < 512 by omega, show k / 128 = 1 by omega, show k % 128 = k - 128 by omega]
  by_cases h2 : k - 128 - 128 < 128
  · simp [h0, h1, h2, show k < 512 by omega, show k / 128 = 2 by omega, show k % 128 = k - 128 - 128 by omega]
  by_cases h3 : k < 512
  · simp [h0, h1, h2, h3, show k / 128 = 3 by omega, show k % 128 = k - 128 - 128 - 128 by omega]
  · simp [h0, h1, h2, h3]
    exact BitVec.getLsbD_of_ge _ _ (by omega)

theorem ofLanes128_lane128 (x : BitVec 512) : ofLanes128 (lane128 x) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLsbD_ofLanes128, lane128, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
    Nat.mod_lt k (show 128 > 0 by omega)]
  congr 1; omega

theorem ofLanes128_ext (f g : Nat → BitVec 128) (h : ∀ j < 4, f j = g j) : ofLanes128 f = ofLanes128 g := by
  simp only [ofLanes128, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)]

/-! ## Products and sums -/

/-- SymCrypt folds over Fin 64, Rind recurses on the number of partial products. -/
theorem symcrypt_clmul (a b : BitVec 64) : Spec.AESGCM.clmul64 a b = clmul a b := by
  have fold (n : Nat) : Fin.foldl n (fun (acc : BitVec 128) i =>
      if b.getLsbD i.val then acc ^^^ (a.zeroExtend 128 <<< i.val) else acc) 0 = clmulAux a b n := by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [Fin.foldl_succ_last, clmulAux]
      simp only [Fin.val_castSucc, Fin.val_last, ih]
      by_cases h : b.getLsbD k <;> simp [h]
  rw [clmul]
  exact fold 64

theorem clmul_zero_right (x : BitVec 64) : clmul x 0 = 0 :=
  toPoly_inj (by rw [toPoly_clmul, toPoly_zero, mul_zero, toPoly_zero])

theorem mulModel_zero (a : BitVec 128) : mulModel a 0 = 0 := by
  have h0 : lo (0 : BitVec 128) = 0 := rfl
  have hs : swap (0 : BitVec 128) = 0 := by decide
  have h1 : hi (0 : BitVec 128) = 0 := rfl
  have h00 : (0 : BitVec 128) ^^^ 0 = 0 := rfl
  simp only [mulModel, h0, h1, h00, hs, clmul_zero_right]

theorem sumPow_range (H : P) : ∀ (n : Nat) (f : Nat → P),
    sumPow H ((List.range n).map f) = ((List.range n).map fun k => gf128MulRev (f k) (gPower H (n - k))).sum
  | 0, f => by simp [sumPow_nil]
  | n + 1, f => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, sumPow_cons, sumPow_range H n, List.length_map,
      List.length_range, List.map_cons, List.sum_cons, List.map_map]
    simp only [Function.comp_def, Nat.sub_zero]
    exact congrArg (_ + ·) (congrArg List.sum (List.map_congr_left fun m _ => by
      rw [show n + 1 - m.succ = n - m by omega]))

/-- The four lanes' sums over the vectors are the sum over the blocks. -/
theorem grid (n : Nat) (hn : 1 ≤ n) (hn' : n ≤ 16) (g : Nat → P) :
    ((List.range 4).map fun i =>
      ((List.range ((n + 3) / 4)).map fun m => if 4 * m + i < n then g (4 * m + i) else 0).sum).sum =
      ((List.range n).map g).sum := by
  interval_cases n <;> simp [List.range_succ] <;> ring

end rind.x86_64
