module
public import Rind.Armv7.Nist.OrderOps
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.armv7.nist

/-! The mid-level scalar operations use the generic order dispatch with
the same four-word modulus as the 32-bit backend. -/

namespace rind.armv7.P256
open low.generic.limb32

abbrev scNat (s : mid.p256.Scalar) : Nat := wordsNat s.val
abbrev n256RInv := nInv
theorem n256RInv_spec : 2 ^ 256 * n256RInv % n256 = 1 % n256 := nInv_spec
theorem n256_lt : n256 < 2 ^ 256 := by unfold n256; decide

private theorem order_eq : mid.p256.CURVE_ORDER = p256.N := by
  unfold mid.p256.CURVE_ORDER p256.N
  rfl

theorem CURVE_ORDER_val : wordsNat mid.p256.CURVE_ORDER.val = n256 := by rw [order_eq, wordsNat_N]

@[step]
theorem scalar_mont_mul_spec (a b : mid.p256.Scalar) (ha : scNat a < n256) (hb : scNat b < n256) :
    mid.p256.Scalar.mont_mul a b ⦃ r => scNat r = n256RInv * scNat a * scNat b % n256 ⦄ := by
  simp only [mid.p256.Scalar.mont_mul, mid.p256.Scalar.Insts.CoreDefaultDefault.default,
    core.default.DefaultArray.default, lift, bind_ok, Array.to_slice_mut, order_eq]
  step with bignum_montmul_spec (Array.repeat 4#usize core.default.DefaultU64.default).to_slice
    a.to_slice b.to_slice (by simp) (by simp) (by simp)
    (by rw [Array.val_to_slice]; exact ha) (by rw [Array.val_to_slice]; exact hb) as ⟨s, hl, hs⟩
  rw [scNat, Array.from_slice_val _ _ hl]
  simpa only [Array.val_to_slice] using hs

@[step]
theorem scalar_as_mont_spec (a : mid.p256.Scalar) (ha : scNat a < n256) :
    mid.p256.Scalar.as_mont a ⦃ r => scNat r = 2 ^ 256 * scNat a % n256 ⦄ := by
  have h : scNat mid.p256.CURVE_ORDER_MM < n256 ∧
      n256RInv * scNat mid.p256.CURVE_ORDER_MM % n256 = 2 ^ 256 % n256 := by
    unfold mid.p256.CURVE_ORDER_MM scNat n256RInv nInv n256
    decide
  apply WP.spec_mono (scalar_mont_mul_spec a mid.p256.CURVE_ORDER_MM ha h.1)
  intro r hr
  rw [hr, mul_right_comm, ← Nat.mod_mul_mod, h.2, Nat.mod_mul_mod]

@[step]
theorem scalar_demont_spec (a : mid.p256.Scalar) (ha : scNat a < n256) :
    mid.p256.Scalar.demont a ⦃ r => scNat r = n256RInv * scNat a % n256 ⦄ := by
  simp only [mid.p256.Scalar.demont, mid.p256.Scalar.Insts.CoreDefaultDefault.default,
    core.default.DefaultArray.default, lift, bind_ok, Array.to_slice_mut, order_eq]
  step with bignum_demont_spec (Array.repeat 4#usize core.default.DefaultU64.default).to_slice
    a.to_slice (by simp) (by simp) (by rw [Array.val_to_slice]; exact ha) as ⟨s, hl, hs⟩
  rw [scNat, Array.from_slice_val _ _ hl]
  simpa only [Array.val_to_slice] using hs

@[step]
theorem scalar_add_spec (a b : mid.p256.Scalar) (ha : scNat a < n256) (hb : scNat b < n256) :
    mid.p256.Scalar.add a b ⦃ r => scNat r = (scNat a + scNat b) % n256 ⦄ := by
  simp only [mid.p256.Scalar.add, mid.p256.Scalar.Insts.CoreDefaultDefault.default,
    core.default.DefaultArray.default, lift, bind_ok, Array.to_slice_mut, order_eq]
  step with bignum_modadd_spec (Array.repeat 4#usize core.default.DefaultU64.default).to_slice
    a.to_slice b.to_slice (by simp) (by simp) (by simp)
    (by rw [Array.val_to_slice]; exact ha) (by rw [Array.val_to_slice]; exact hb) as ⟨s, hl, hs⟩
  rw [scNat, Array.from_slice_val _ _ hl]
  simpa only [Array.val_to_slice] using hs

@[step]
theorem scalar_inv_spec (a : mid.p256.Scalar) (ha0 : 0 < scNat a) (ha : scNat a < n256) :
    mid.p256.Scalar.inv a ⦃ r => scNat r < n256 ∧ scNat a * scNat r % n256 = 1 ⦄ := by
  simp only [mid.p256.Scalar.inv, mid.p256.Scalar.Insts.CoreDefaultDefault.default,
    core.default.DefaultArray.default, lift, bind_ok, Array.to_slice_mut, order_eq]
  step with bignum_modinv_spec (Array.repeat 4#usize core.default.DefaultU64.default).to_slice
    a.to_slice (Array.repeat 12#usize 0#u64).to_slice (by simp) (by simp) as ⟨s, _, _, hl, hs, _, he⟩
  rw [scNat, Array.from_slice_val _ _ hl]
  simp only [Array.val_to_slice] at he
  exact ⟨hs, he (by rw [Nat.mod_eq_of_lt ha]; exact ha0.ne')⟩

end rind.armv7.P256
