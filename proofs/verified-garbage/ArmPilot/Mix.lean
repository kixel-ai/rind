module
public import ArmPilot.Long
import Std.Tactic.BVDecide

public section
namespace ArmPilot
open VG.AArch64

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

-- Compare the two Sail tables and the implicit coefficient of one
-- against multiplication in VG's GF(2⁸), on every possible byte.
private theorem coefficients : ∀ x : BitVec 8,
    FFmul02 x = VG.VectorCrypto.aesMul 2 x ∧ FFmul03 x = VG.VectorCrypto.aesMul 3 x ∧
    x = VG.VectorCrypto.aesMul 1 x := by decide +kernel

private theorem inverse_coefficients : ∀ x : BitVec 8,
    FFmul09 x = VG.VectorCrypto.aesMul 9 x ∧ FFmul0B x = VG.VectorCrypto.aesMul 11 x ∧
    FFmul0D x = VG.VectorCrypto.aesMul 13 x ∧ FFmul0E x = VG.VectorCrypto.aesMul 14 x := by
  decide +kernel

private theorem mix (x : BitVec 128) : AESMixColumns x = pure (aesMixColumns x) := by
  rw [AESMixColumns, aesMixColumns, aesMixWith, pack_bytes]
  congr 2
  funext i
  have index (k : Nat) :
      4 * (i / 4) + (i + k) % 4 = (i % 4 + k) % 4 + 4 * (i / 4) := by
    rw [Nat.mod_add_mod, Nat.add_comm]
  simp only [index, vbyte, (coefficients _).1, (coefficients _).2.1, ← (coefficients _).2.2]

private theorem inv_mix (x : BitVec 128) : AESInvMixColumns x = pure (aesInvMixColumns x) := by
  rw [AESInvMixColumns, aesInvMixColumns, aesMixWith, pack_bytes]
  congr 2
  funext i
  have index (k : Nat) :
      4 * (i / 4) + (i + k) % 4 = (i % 4 + k) % 4 + 4 * (i / 4) := by
    rw [Nat.mod_add_mod, Nat.add_comm]
  simp only [index, vbyte, (inverse_coefficients _).1, (inverse_coefficients _).2.1,
    (inverse_coefficients _).2.2.1, (inverse_coefficients _).2.2.2]

theorem aesmc_refines (d n : VReg) : Refines execute (.vop (.aesmc d n)) := by
  apply simd_refines (d := d) (value := fun s => aesMixColumns (s.v n))
    (misc_words d n n).1 rfl (fun _ => rfl)
  intro s b h
  simp only [execute, run, decode_aesmc_advsimd_aarch64_instrs_vector_crypto_aes_mix, vec_nat,
    execute_aarch64_instrs_vector_crypto_aes_mix, ← h.low, mix]
  rfl

theorem aesimc_refines (d n : VReg) : Refines execute (.vop (.aesimc d n)) := by
  apply simd_refines (d := d) (value := fun s => aesInvMixColumns (s.v n))
    (aesimc_word d n) rfl (fun _ => rfl)
  intro s b h
  simp only [execute, run, decode_aesimc_advsimd_aarch64_instrs_vector_crypto_aes_mix, vec_nat,
    execute_aarch64_instrs_vector_crypto_aes_mix, ← h.low, inv_mix]
  rfl

private theorem byte_products (hi : Bool) (x y : BitVec 2048) :
    lanes (fun i => PolynomialMult ((sourcePart hi x).extractLsb' (i*8) 8)
        ((sourcePart hi y).extractLsb' (i*8) 8)) 7 =
      ofVHalves (fun i => polyMul8 (vbyte (x.setWidth 128) ((if hi then 8 else 0) + i))
        (vbyte (y.setWidth 128) ((if hi then 8 else 0) + i))) := by
  have byte (z : BitVec 2048) (i : Nat) (lt : i < 8) : (sourcePart hi z).extractLsb' (i*8) 8 =
      vbyte (z.setWidth 128) ((if hi then 8 else 0) + i) := by
    cases hi <;> simp (disch := omega) [sourcePart, vbyte, BitVec.extractLsb'_setWidth_of_le,
      extractHigh, Nat.mul_add, Nat.mul_comm, Nat.add_comm]
  rw [pack_halves]
  simp (disch := decide) only [ofVHalves, byte]
  rfl

theorem poly_refines (hi : Bool) (d n m : VReg) :
    Refines execute (.vop (.pmull hi d n m)) ∧ Refines execute (.vop (.pmull8 hi d n m)) := by
  obtain ⟨large, small, _⟩ := widen_product_words hi d n m
  constructor
  · apply simd_refines (d := d) (value := fun s => polyMul (vdword (s.v n) (if hi then 1 else 0))
      (vdword (s.v m) (if hi then 1 else 0))) large rfl (fun _ => rfl)
    intro s a h
    have lane (x : BitVec 2048) : vdword (x.setWidth 128) (if hi then 1 else 0) = ((sourcePart hi x).extractLsb' 0 64) := by
      cases hi <;> simp [sourcePart, vdword] <;> bv_decide
    simp only [execute, run, decode_pmull_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly,
      lane, vec_nat, ← h.low]
    cases hi <;> rfl
  · apply simd_refines (d := d) (value := fun s => ofVHalves fun i =>
      polyMul8 (vbyte (s.v n) ((if hi then 8 else 0) + i)) (vbyte (s.v m) ((if hi then 8 else 0) + i)))
      small rfl (fun _ => rfl)
    intro s a h
    rw [← h.low, ← h.low, ← byte_products]
    simp only [execute, run, decode_pmull_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly,
      vec_nat]
    cases hi <;> rfl

end ArmPilot
