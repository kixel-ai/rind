-- Copyright (c) Individual contributors.
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause

module

public import VerifiedGarbage.Spec.Ctr
public import VerifiedGarbage.Spec.Gcm
import VerifiedGarbage.Proof.Cmac.Dbl32
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PowLit

@[expose] public section

namespace VG.Proof.Aes.Counter

open VG.Spec

/-- The 16-byte encoding used by CTR. -/
abbrev be128 (x : Nat) := Ctr.ofNat x 16

/-- The big-endian value of a byte string. -/
def beVal (bs : List Byte) : Nat := Ctr.toNat bs

theorem beVal_foldl (bs : List Byte) (a : Nat) :
    bs.foldl (fun acc b => 256 * acc + b.toNat) a = a * 256 ^ bs.length + beVal bs := by
  induction bs generalizing a with
  | nil => simp [beVal, Ctr.toNat]
  | cons b bs ih =>
    simp only [List.foldl_cons, beVal, Ctr.toNat, List.length_cons] at ih ⊢
    rw [ih, ih (256 * 0 + b.toNat), Nat.pow_succ]
    simp only [Nat.mul_zero, Nat.zero_add]
    grind

theorem beVal_append (xs ys : List Byte) : beVal (xs ++ ys) = beVal xs * 256 ^ ys.length + beVal ys := by
  rw [beVal, Ctr.toNat, List.foldl_append, beVal_foldl]; rfl

theorem beVal_cons (b : Byte) (bs : List Byte) : beVal (b :: bs) = b.toNat * 256 ^ bs.length + beVal bs := by
  rw [show b :: bs = [b] ++ bs from rfl, beVal_append]; simp [beVal, Ctr.toNat]

theorem beVal_lt : ∀ bs : List Byte, beVal bs < 256 ^ bs.length
  | [] => by simp [beVal, Ctr.toNat]
  | b :: bs => by
    rw [beVal_cons, List.length_cons, Nat.pow_succ]
    have := beVal_lt bs
    have := b.isLt
    have : b.toNat * 256 ^ bs.length + 256 ^ bs.length ≤ 256 ^ bs.length * 256 := by
      rw [← Nat.succ_mul, Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega_arith)
    omega_arith

theorem toNat_inc32 (x : Gcm.Block) :
    (Gcm.inc32 x).toNat = x.toNat / 2 ^ 32 * 2 ^ 32 + (x.toNat % 2 ^ 32 + 1) % 2 ^ 32 := by
  simp only [Gcm.inc32, BitVec.toNat_append, BitVec.extractLsb'_toNat, BitVec.toNat_add,
    Nat.shiftRight_eq_div_pow]
  have hx := x.isLt
  rw [← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide)), Nat.shiftLeft_eq, Nat.pow_zero, Nat.div_one,
    Nat.mod_eq_of_lt (a := x.toNat / 2 ^ 32) (by omega_arith)]
  rfl

theorem toBytes_be128 (x : Nat) : Spec.Gcm.toBytes (BitVec.ofNat 128 x) = be128 x := by
  simp only [Spec.Gcm.toBytes, be128, Ctr.ofNat, Nat.reduceSub]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have : 2 ^ 128 = 2 ^ (8 * (15 - i)) * 2 ^ (128 - 8 * (15 - i)) := by
    rw [← Nat.pow_add]; congr 1; omega_using []
  rw [this, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega_using [])),
    show 256 ^ (15 - i) = 2 ^ (8 * (15 - i)) by rw [Nat.pow_mul]]

theorem beNat_eq (q : List Byte) : Spec.Gcm.ofBytes q = BitVec.ofNat 128 (beVal q) := rfl

theorem length_be128 (x : Nat) : (be128 x).length = 16 := by simp [be128, Ctr.ofNat]

/-- The block of `be128 x` is `x mod 2¹²⁸`. -/
theorem ofBytes_be128 (x : Nat) : Gcm.ofBytes (be128 x) = BitVec.ofNat 128 x := by
  rw [← toBytes_be128, Proof.Cmac.ofBytes_toBytes]

/-- `inc₃₂` adds 1 unless the last 32 bits wrap around. -/
theorem inc32_ofNat {x : Nat} (hx : x % 2 ^ 32 + 1 < 2 ^ 32) (h128 : x < 2 ^ 128) :
    Gcm.inc32 (BitVec.ofNat 128 x) = BitVec.ofNat 128 (x + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_inc32, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h128,
    Nat.mod_eq_of_lt (a := x % 2 ^ 32 + 1) hx]
  have : x + 1 < 2 ^ 128 := by omega_using [hx, h128]
  rw [Nat.mod_eq_of_lt this]
  omega_using []

/-- From a counter block `q` whose last 32 bits do not wrap around in `k`
increments, the `i`-th counter block, `i < k`, is `q + i`. -/
theorem repeat_inc32 {q : List Byte} (hq : q.length = 16) {k : Nat} (hk : beVal q % 2 ^ 32 + k ≤ 2 ^ 32) :
    ∀ i < k, Nat.repeat Gcm.inc32 i (Gcm.ofBytes q) = Gcm.ofBytes (be128 (beVal q + i)) := by
  have hb : beVal q < 2 ^ 128 := by
    have := beVal_lt q; rw [hq] at this; simpa using this
  intro i hi
  rw [ofBytes_be128]
  induction i with
  | zero => rw [beNat_eq]; rfl
  | succ i ih =>
    rw [Nat.repeat, ih (by omega_using [hi]), inc32_ofNat (by omega_using [hk, hi]) (by omega_using [hk, hb, hi]), Nat.add_assoc]

end VG.Proof.Aes.Counter
