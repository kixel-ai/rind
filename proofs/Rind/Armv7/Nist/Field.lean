module
public import Rind.Armv7.Nist.Fiat
public import Rind.Armv7.Nist.Limbs
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! The generated field routines as called by rind's 32-bit P-256 backend. -/

namespace rind.armv7.nist
open low.generic.limb32

@[step]
theorem fe_add_spec (x y : Limbs) (hx : eval256 x < p256) (hy : eval256 y < p256) :
    low.generic.limb32.p256.fe_add x y ⦃ r =>
      eval256 r = (eval256 x + eval256 y) % p256 ⦄ :=
  fiat_p256_add_spec (Array.repeat 8#usize 0#u32) x y hx hy

@[step]
theorem fe_sub_spec (x y : Limbs) (hx : eval256 x < p256) (hy : eval256 y < p256) :
    low.generic.limb32.p256.fe_sub x y ⦃ r =>
      eval256 r = (eval256 x + p256 - eval256 y) % p256 ⦄ :=
  fiat_p256_sub_spec (Array.repeat 8#usize 0#u32) x y hx hy

@[step]
theorem fe_opp_spec (x : Limbs) (hx : eval256 x < p256) :
    low.generic.limb32.p256.fe_opp x ⦃ r =>
      eval256 r = (p256 - eval256 x) % p256 ⦄ :=
  fiat_p256_opp_spec (Array.repeat 8#usize 0#u32) x hx

@[step]
theorem fe_to_mont_spec (x : Limbs) (hx : eval256 x < p256) :
    low.generic.limb32.p256.fe_to_mont x ⦃ r =>
      eval256 r = 2 ^ 256 * eval256 x % p256 ⦄ :=
  fiat_p256_to_montgomery_spec (Array.repeat 8#usize 0#u32) x hx

/-- Cancel the Montgomery radix using the inverse in the group specification. -/
theorem decode_p256 (r x : Nat) (hr : r < p256) (he : 2 ^ 256 * r % p256 = x) :
    r = p256RInv * x % p256 := by
  rw [← he, Nat.mul_mod_mod, ← Nat.mul_assoc, Nat.mul_comm p256RInv,
    ← Nat.mod_mul_mod, p256RInv_spec.2, Nat.one_mul, Nat.mod_eq_of_lt hr]

@[step]
theorem fe_from_mont_spec (x : Limbs) (hx : eval256 x < p256) :
    low.generic.limb32.p256.fe_from_mont x ⦃ r =>
      eval256 r = p256RInv * eval256 x % p256 ⦄ := by
  unfold low.generic.limb32.p256.fe_from_mont
  apply WP.spec_mono (fiat_p256_from_montgomery_spec _ x hx)
  exact fun _ h => decode_p256 _ _ h.1 h.2

/-- Selection also covers an unreduced subtraction result. -/
@[step]
theorem select_words_spec (f : U8) (x y : Limbs) (hf : f.val ≤ 1) :
    low.generic.limb32.p256.select_words f x y ⦃ r =>
      r = if f.val = 0 then x else y ⦄ :=
  fiat_p256_selectznz_spec (Array.repeat 8#usize 0#u32) f x y hf

private theorem nonzero_bit (x : BitVec 32) :
    (x ||| -x) >>> (31 : Nat) = if x = 0#32 then 0#32 else 1#32 := by
  rw [top_bit, BitVec.msb_or]
  simp only [BitVec.msb_eq_decide, BitVec.toNat_neg, Bool.or_eq_true, decide_eq_true_eq,
    BitVec.toNat_eq, BitVec.toNat_ofNat]
  have := x.isLt
  split_ifs <;> first | rfl | omega

/-- The flag is one bit even though fiat-crypto returns an arbitrary nonzero word. -/
@[step]
theorem nonzero_spec (x : Limbs) (hx : eval256 x < p256) :
    low.generic.limb32.p256.nonzero x ⦃ r =>
      r.val = if eval256 x = 0 then 0 else 1 ⦄ := by
  unfold low.generic.limb32.p256.nonzero
  step with fiat_p256_nonzero_spec _ x hx as ⟨any, ha⟩
  simp only [core.num.U32.wrapping_neg, low.ct.opaque, U32.Insts.RindLowCtOpaque.opaque,
    U8.Insts.RindLowCtOpaque.opaque, low.ct.opaque_u32, lift, bind_ok]
  rw [show core.num.U32.BITS - 1#u32 = ok 31#u32 from rfl, bind_ok]
  step as ⟨hi, _, hhi⟩
  have hh : hi.bv = if any.bv = 0 then 0#32 else 1#32 := by
    exact hhi.trans (nonzero_bit any.bv)
  have hz : any.bv = 0 ↔ eval256 x = 0 := by
    rw [BitVec.toNat_eq, UScalar.bv_toNat]
    exact ha
  simp only [UScalar.cast_val_eq, UScalarTy.numBits, ← UScalar.bv_toNat hi, hh, hz]
  split <;> rfl

end rind.armv7.nist
