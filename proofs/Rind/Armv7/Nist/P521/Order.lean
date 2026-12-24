module
public import Rind.Armv7.CtEqual
public import Rind.Nist
public import Rind.Armv7.Nist.Funs
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! The generic scalar operations select P-521 on its nine-word group order. -/

namespace rind.armv7.nist.P521
open rind.armv7.nist.low.generic

/-- The little-endian modulus in the Rust implementation is the group order. -/
theorem wordsNat_N : wordsNat limb32.p521.N.val = n521 := by
  unfold limb32.p521.N
  rfl

/-- The length test skips P-256 and P-384. The nine-word comparison then succeeds. -/
theorem order_n521 : order.order limb32.p521.N.to_slice = ok (some order.Order.N521) := by
  have h := bignum_eq_spec limb32.p521.N.to_slice limb32.p521.N.to_slice rfl
  cases he : low.portable.bignum_eq.bignum_eq limb32.p521.N.to_slice limb32.p521.N.to_slice <;>
    simp [he] at h
  subst_vars
  simp only [order.order, lift, bind_ok,
    order.order.closure.Insts.CoreOpsFunctionFnTupleShared2SliceU64Bool.call,
    show limb32.p521.N.to_slice.len ≠ limb32.p256.N.to_slice.len by scalar_tac,
    show limb32.p521.N.to_slice.len ≠ limb32.p384.N.to_slice.len by scalar_tac,
    ↓reduceIte, Bool.false_eq_true, he, low.ct.into_public]

theorem montmul_n521 (z x y : Slice U64) :
    order.bignum_montmul z x y limb32.p521.N.to_slice =
      limb32.p521.bignum_montmul z x y limb32.p521.N.to_slice := by
  unfold order.bignum_montmul
  simp

theorem demont_n521 (z x : Slice U64) :
    order.bignum_demont z x limb32.p521.N.to_slice =
      limb32.p521.bignum_demont z x limb32.p521.N.to_slice := by
  unfold order.bignum_demont
  simp

theorem modadd_n521 (z x y : Slice U64) :
    order.bignum_modadd z x y limb32.p521.N.to_slice =
      limb32.p521.bignum_modadd z x y limb32.p521.N.to_slice := by
  simp only [order.bignum_modadd, order_n521, bind_ok]

theorem modinv_n521 (z x t : Slice U64) :
    order.bignum_modinv z x limb32.p521.N.to_slice t =
      limb32.p521.bignum_modinv z x limb32.p521.N.to_slice t := by
  simp only [order.bignum_modinv, order_n521, bind_ok]

end rind.armv7.nist.P521
