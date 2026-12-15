module
public import Rind.Armv7.Nist.P384.Fiat
public import Rind.Armv7.Nist.Limbs
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! The generated field routines as called by rind's 32-bit P-384 backend. -/

namespace rind.armv7.nist.P384
open low.generic.limb32

@[step]
theorem fe_add_spec (x y : Limbs384) (hx : eval384 x < p384) (hy : eval384 y < p384) :
    low.generic.limb32.p384.fe_add x y ⦃ r =>
      eval384 r = (eval384 x + eval384 y) % p384 ⦄ :=
  fiat_p384_add_spec (Array.repeat 12#usize 0#u32) x y hx hy

@[step]
theorem fe_sub_spec (x y : Limbs384) (hx : eval384 x < p384) (hy : eval384 y < p384) :
    low.generic.limb32.p384.fe_sub x y ⦃ r =>
      eval384 r = (eval384 x + p384 - eval384 y) % p384 ⦄ :=
  fiat_p384_sub_spec (Array.repeat 12#usize 0#u32) x y hx hy

@[step]
theorem fe_to_mont_spec (x : Limbs384) (hx : eval384 x < p384) :
    low.generic.limb32.p384.fe_to_mont x ⦃ r =>
      eval384 r = 2 ^ 384 * eval384 x % p384 ⦄ :=
  fiat_p384_to_montgomery_spec (Array.repeat 12#usize 0#u32) x hx

/-- Cancel the Montgomery radix using the inverse in the group specification. -/
theorem decode_p384 (r x : Nat) (hr : r < p384) (he : 2 ^ 384 * r % p384 = x) :
    r = p384RInv * x % p384 := by
  rw [← he, Nat.mul_mod_mod, ← Nat.mul_assoc, Nat.mul_comm p384RInv,
    ← Nat.mod_mul_mod, p384RInv_spec.2, Nat.one_mul, Nat.mod_eq_of_lt hr]

/-- The flag is one bit even though fiat-crypto returns an arbitrary nonzero word. -/
@[step]
theorem nonzero_spec (x : Limbs384) (hx : eval384 x < p384) :
    low.generic.limb32.p384.nonzero x ⦃ r =>
      r.val = if eval384 x = 0 then 0 else 1 ⦄ := by
  unfold low.generic.limb32.p384.nonzero
  step with fiat_p384_nonzero_spec _ x hx as ⟨any, ha⟩
  simp only [core.num.U32.wrapping_neg, low.ct.opaque, U32.Insts.RindLowCtOpaque.opaque,
    U8.Insts.RindLowCtOpaque.opaque, low.ct.opaque_u32, lift, bind_ok]
  rw [show core.num.U32.BITS - 1#u32 = ok 31#u32 from rfl, bind_ok]
  step as ⟨hi, _, hhi⟩
  have hh : hi.bv = if any.bv = 0 then 0#32 else 1#32 := by
    exact hhi.trans (nonzero_bit any.bv)
  have hz : any.bv = 0 ↔ eval384 x = 0 := by
    rw [BitVec.toNat_eq, UScalar.bv_toNat]
    exact ha
  simp only [UScalar.cast_val_eq, UScalarTy.numBits, ← UScalar.bv_toNat hi, hh, hz]
  split <;> rfl

/-- The two curves use the same word operations, including the widening
casts and the split back into low and high halves. -/
@[step]
theorem mul_add_spec (a b c d : U32) :
    p384_mul.mul_add a b c d ⦃ r =>
      r.1.val + 2 ^ 32 * r.2.val = a.val * b.val + c.val + d.val ⦄ :=
  nist.mul_add_spec a b c d

@[step]
theorem add_spec (a b c : U32) :
    p384_mul.add a b c ⦃ r =>
      r.1.val + 2 ^ 32 * r.2.val = a.val + b.val + c.val ⦄ :=
  nist.add_spec a b c

end rind.armv7.nist.P384
