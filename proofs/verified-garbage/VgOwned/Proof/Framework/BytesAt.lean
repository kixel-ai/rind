-- Copyright (c) Individual contributors.
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause

module

public import VerifiedGarbage.Spec.Aes
public import VerifiedGarbage.Proof.Framework.WriteBytes
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.InstancePriority
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Framework.PlainSimp

@[expose] public section

namespace VG.Proof.Framework.BytesAt

open VG VG.WriteBytes
open VG.Spec.Aes (bytesAt)

theorem length_bytesAt (m : Mem) (p : Addr) (n : Nat) : (bytesAt m p n).length = n := by
  simp [bytesAt]

theorem getElem_bytesAt (m : Mem) (p : Addr) {n i : Nat} (hi : i < n) :
    (bytesAt m p n)[i]'(by rw [length_bytesAt]; exact hi) = m (p + BitVec.ofNat 64 i) := by
  simp [bytesAt]

theorem toNat_ofNat64 {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- `xs` written at `p + o`, inside the `n` bytes at `p`. -/
theorem bytesAt_writeBytes_at (m : Mem) (p : Addr) {o n : Nat} (xs : List Byte) (h : o + xs.length ≤ n)
    (hn : n < 2 ^ 64) :
    bytesAt (writeBytes m (p + BitVec.ofNat 64 o) xs) p n =
      (bytesAt m p n).take o ++ xs ++ (bytesAt m p n).drop (o + xs.length) := by
  apply List.ext_getElem (by simp [length_bytesAt]; omega_using [h])
  intro i h₁ h₂
  rw [getElem_bytesAt _ _ (by rw [length_bytesAt] at h₁; exact h₁)]
  simp only [writeBytes]
  have hi : i < n := by rw [length_bytesAt] at h₁; exact h₁
  have e : (p + BitVec.ofNat 64 i - (p + BitVec.ofNat 64 o)).toNat = (i + (2 ^ 64 - o)) % 2 ^ 64 := by
    rw [Offset.add_sub_add_left, BitVec.toNat_sub, toNat_ofNat64 (by omega_using [h, hn]), toNat_ofNat64 (by omega_using [hn, hi])]
    omega_using []
  rw [e]
  have hl := length_bytesAt m p n
  by_cases hlo : i < o
  · rw [show (i + (2 ^ 64 - o)) % 2 ^ 64 = 2 ^ 64 - o + i by omega_using [h, hn, hlo]]
    simp only [show ¬ (2 ^ 64 - o + i < xs.length) by omega_using [h, hn], ite_false]
    rw [List.getElem_append_left (by simp [hl]; omega_using [h, hlo]), List.getElem_append_left (by simp [hl]; omega_using [h, hlo]),
      List.getElem_take, getElem_bytesAt _ _ hi]
  · rw [show (i + (2 ^ 64 - o)) % 2 ^ 64 = i - o by omega_using [hn, hi, hlo]]
    by_cases hhi : i < o + xs.length
    · simp only [show i - o < xs.length by omega_using [hlo, hhi], ite_true]
      rw [List.getElem_append_left (by simp [hl]; omega_using [h, hhi]), List.getElem_append_right (by simp [hl]; omega_using [hlo])]
      simp only [List.length_take, hl, List.getD_eq_getElem?_getD, Nat.min_eq_left (show o ≤ n by omega_using [h]),
        List.getElem?_eq_getElem (show i - o < xs.length by omega_using [hlo, hhi]), Option.getD_some]
    · simp only [show ¬ (i - o < xs.length) by omega_using [hhi], ite_false]
      rw [List.getElem_append_right (by simp [hl]; omega_using [hhi]), List.getElem_drop]
      simp only [List.length_append, List.length_take, hl, Nat.min_eq_left (show o ≤ n by omega_using [h])]
      rw [getElem_bytesAt _ _ (by omega_using [hi, hhi]), show o + xs.length + (i - (o + xs.length)) = i by omega_using [hhi]]

/-- The bytes at `p + a` are those at `p` from the `a`-th on. -/
theorem bytesAt_offset (m : Mem) (p : Addr) {a b n : Nat} (h : a + b ≤ n) :
    bytesAt m (p + BitVec.ofNat 64 a) b = ((bytesAt m p n).drop a).take b := by
  apply List.ext_getElem (by simp [bytesAt]; omega_arith)
  intro k h₁ h₂
  simp only [bytesAt, List.length_map, List.length_range] at h₁
  simp [bytesAt, BitVec.add_assoc, BitVec.ofNat_add]

theorem bytesAt_append (m : Mem) (p : Addr) (a b : Nat) :
    bytesAt m p (a + b) =
      bytesAt m p a ++ bytesAt m (p + BitVec.ofNat 64 a) b := by
  simp only [bytesAt, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, BitVec.add_assoc, BitVec.ofNat_add]

theorem bytesAt_prefix (m : Mem) (p : Addr) {a n : Nat} (h : a ≤ n) :
    bytesAt m p a = (bytesAt m p n).take a := by
  rw [show n = a + (n - a) by omega_using [h], bytesAt_append, List.take_left' (length_bytesAt _ _ _)]

end VG.Proof.Framework.BytesAt
