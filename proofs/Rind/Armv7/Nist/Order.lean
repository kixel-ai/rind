module
public import Rind.Exec.Nist
public import Rind.Armv7.CtEqual
public import Rind.Armv7.Nist.Funs
public section
open Aeneas Aeneas.Std Result rind.spec

/-! The generic scalar operations select P-256 on its four-word group order. -/

namespace rind.armv7.nist
open rind.armv7.nist.low.generic

/-- The little-endian modulus in the Rust implementation is the group order. -/
theorem wordsNat_N : wordsNat limb32.p256.N.val = n256 := by
  unfold limb32.p256.N
  rfl

/-- Both the length check and the constant-time comparison pass before the
other moduli are read. -/
theorem order_n256 : order.order limb32.p256.N.to_slice = ok (some order.Order.N256) := by
  have h := bignum_eq_spec limb32.p256.N.to_slice limb32.p256.N.to_slice rfl
  cases he : low.portable.bignum_eq.bignum_eq limb32.p256.N.to_slice limb32.p256.N.to_slice <;>
    simp [he] at h
  subst_vars
  simp only [order.order, lift, bind_ok,
    order.order.closure.Insts.CoreOpsFunctionFnTupleShared2SliceU64Bool.call,
    ite_true, he, low.ct.into_public]

theorem montmul_n256 (z x y : Slice U64) :
    order.bignum_montmul z x y limb32.p256.N.to_slice =
      limb32.p256.bignum_montmul z x y limb32.p256.N.to_slice := by
  unfold order.bignum_montmul
  simp

theorem demont_n256 (z x : Slice U64) :
    order.bignum_demont z x limb32.p256.N.to_slice =
      limb32.p256.bignum_demont z x limb32.p256.N.to_slice := by
  unfold order.bignum_demont
  simp

theorem modadd_n256 (z x y : Slice U64) :
    order.bignum_modadd z x y limb32.p256.N.to_slice =
      limb32.p256.bignum_modadd z x y limb32.p256.N.to_slice := by
  simp only [order.bignum_modadd, order_n256, bind_ok]

theorem modinv_n256 (z x t : Slice U64) :
    order.bignum_modinv z x limb32.p256.N.to_slice t =
      limb32.p256.bignum_modinv z x limb32.p256.N.to_slice t := by
  simp only [order.bignum_modinv, order_n256, bind_ok]

end rind.armv7.nist
