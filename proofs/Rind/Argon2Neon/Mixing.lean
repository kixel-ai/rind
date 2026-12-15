module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Neon.Funs
public import Rind.Argon2.Pairs
public import Rind.Argon2.MixingSpec
public import Rind.Argon2.Rotations
@[expose] public section
open Aeneas Aeneas.Std Result rind.simd rind.vale
open core.core_arch.arm_shared.neon.generated core.core_arch.aarch64.neon.generated
open rind.argon2neon.low.aarch64.argon2

namespace Rind.Argon2.Neon
open Pairs

private theorem halves (a b c d : BitVec 32) :
    lane64 ((d ++ c) ++ (b ++ a)) 0 = b ++ a ∧
    lane64 ((d ++ c) ++ (b ++ a)) 1 = d ++ c :=
  ⟨lo _ _, hi _ _⟩

private theorem product (a b c d : BitVec 32) :
    vmull_u32 (b ++ a) (d ++ c) =
      ok ((b.setWidth 64 * d.setWidth 64) ++ (a.setWidth 64 * c.setWidth 64)) := by
  simp only [vmull_u32, BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left]

private theorem accumulate (x y z : BitVec 64) :
    x + z + (y + z) = x + y + z * 2#64 := by
  rw [BitVec.mul_two, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc z,
    BitVec.add_comm z y, BitVec.add_assoc y]

theorem umull_spec (a b c d e f g h : U64) :
    blamka2_umull (pair a b) (pair c d) (pair e f) (pair g h) =
      ok (pair (modifiedAdd a e) (modifiedAdd b f), pair (modifiedAdd c g) (modifiedAdd d h)) := by
  simp only [blamka2_umull, vreinterpretq_u32_u64, vuzp1q_u32, vget_low_u32, vmull_high_u32,
    vaddq_u64, bind_ok, pair, even, lo, hi, halves, product, modifiedAdd, blaMka, ← BitVec.mul_two]
  rfl

theorem umlal_spec (a b c d e f g h : U64) :
    blamka2_umlal (pair a b) (pair c d) (pair e f) (pair g h) =
      ok (pair (modifiedAdd a e) (modifiedAdd b f), pair (modifiedAdd c g) (modifiedAdd d h)) := by
  simp only [blamka2_umlal, vuzp1q_u32, vget_low_u32, vmull_high_u32, vaddq_u64, bind_ok,
    pair, even, lo, hi, halves, product, accumulate, modifiedAdd, blaMka]
  rfl

private theorem shuffle (a b : U64) (mask : BitVec 128) (n : Nat) (hn : n < 8)
    (hm : ∀ i < 16, (byte mask i).toNat = i / 8 * 8 + (i + n) % 8) :
    vqtbl1q_u8 (pair a b) mask =
      ok (b.bv.rotateRight (8 * n) ++ a.bv.rotateRight (8 * n)) := by
  simp only [vqtbl1q_u8, ok.injEq]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [getLsbD_ofBytes _ hk, hm _ (by omega), ite_eq_left (by omega)]
  exact shift_byte a b n hn k hk

theorem turn32 (a b c d : U64) :
    neon.xor_rotr32 (pair a b) (pair c d) =
      ok (pair (rotateXor a c 32#u32) (rotateXor b d 32#u32)) := by
  simp only [neon.xor_rotr32, veorq_u64, vreinterpretq_u32_u64, vrev64q_u32, vreinterpretq_u64_u32,
    bind_ok, pair, append_xor, lo, hi]
  rfl

theorem turn24 (a b c d : U64) :
    neon.xor_rotr24 (pair a b) (pair c d) =
      ok (pair (rotateXor a c 24#u32) (rotateXor b d 24#u32)) := by
  rw [neon.xor_rotr24, xor_pair, shuffle _ _ _ 3 (by decide)]
  · rfl
  · intro i hi; interval_cases i <;> decide

theorem turn16 (a b c d : U64) :
    neon.xor_rotr16 (pair a b) (pair c d) =
      ok (pair (rotateXor a c 16#u32) (rotateXor b d 16#u32)) := by
  rw [neon.xor_rotr16, xor_pair, shuffle _ _ _ 2 (by decide)]
  · rfl
  · intro i hi; interval_cases i <;> decide

theorem turn63 (a b c d : U64) :
    neon.xor_rotr63 (pair a b) (pair c d) =
      ok (pair (rotateXor a c 63#u32) (rotateXor b d 63#u32)) := by
  have hn : (63#i32).bv.toNat = 63 := rfl
  simp only [neon.xor_rotr63, veorq_u64, vshrq_n_u64, vaddq_u64, bind_ok, pair, append_xor,
    lo, hi, hn, rotate63_word]
  rfl

theorem xar (n : Std.I32) (a b c d : U64) :
    vxarq_u64 n (pair a b) (pair c d) =
      ok (pair (rotateXor a c ⟨n.bv⟩) (rotateXor b d ⟨n.bv⟩)) := by
  simp only [vxarq_u64, pair, lo, hi]
  rfl

theorem align (a b c d : U64) :
    rind.argon2neon.low.aarch64.argon2.ext (pair a b) (pair c d) = ok (pair b c) := by
  have hn : (8#i32).bv.toNat % 16 = 8 := rfl
  simp only [rind.argon2neon.low.aarch64.argon2.ext, vreinterpretq_u8_u64, vextq_u8, bind_ok,
    vreinterpretq_u64_u8, pair, ok.injEq, hn]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
    hk, decide_true, Bool.true_and, Nat.reduceMul]
  split_ifs <;> first | omega | (congr 1; omega)

end Rind.Argon2.Neon
