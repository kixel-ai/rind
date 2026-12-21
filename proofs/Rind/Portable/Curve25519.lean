module
public import Rind.Portable.X25519Bytes
public import Rind.Portable.Entry
public import Rind.Portable.BignumEq
public import Rind.Dalek
import Proofs.Montgomery.MulClamped
import Proofs.Montgomery.MulBaseClamped
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

namespace rind.portable

/-- Both serial backends use the same byte interface and RFC 7748 spec. -/
def cpuX25519Base (k : Nat) : Nat := rfcx25519 k 9

/-- `MontgomeryPoint::mul_clamped`: RFC 7748's `X25519(bytes, P)`. -/
@[step]
theorem dalek_mul_clamped_spec (P : curve25519_dalek.montgomery.MontgomeryPoint)
    (bytes : Std.Array U8 32#usize) :
    curve25519_dalek.montgomery.MontgomeryPoint.mul_clamped P bytes ⦃ r =>
      r.toVector = curve25519.X25519 bytes.toVector P.toVector ⦄ :=
  Curve25519Dalek.montgomery.MontgomeryPoint.mul_clamped_spec P bytes

/-- `MontgomeryPoint::mul_base_clamped`: RFC 7748's `X25519(bytes, 9)`. -/
@[step]
theorem dalek_mul_base_clamped_spec (bytes : Std.Array U8 32#usize) :
    curve25519_dalek.montgomery.MontgomeryPoint.mul_base_clamped bytes ⦃ r =>
      r.toVector = curve25519.X25519 bytes.toVector (curve25519.encodeUCoordinate 9) ⦄ :=
  Curve25519Dalek.montgomery.MontgomeryPoint.mul_base_clamped_spec bytes

/-- `to_bytes` is `mid::util::u64x4_to_little_endian`, whose code it copies. -/
theorem to_bytes_eq (w : Std.Array U64 4#usize) :
    low.portable.curve25519.to_bytes w = mid.util.u64x4_to_little_endian w := by
  unfold low.portable.curve25519.to_bytes mid.util.u64x4_to_little_endian
    low.portable.curve25519.to_bytes_loop mid.util.u64x4_to_little_endian_loop
    low.portable.curve25519.to_bytes_loop.body mid.util.u64x4_to_little_endian_loop.body
  rfl

/-- `from_bytes` is `mid::util::little_endian_to_u64x4`, whose code it copies. -/
theorem from_bytes_eq (b : Std.Array U8 32#usize) :
    low.portable.curve25519.from_bytes b = mid.util.little_endian_to_u64x4 b := by
  unfold low.portable.curve25519.from_bytes mid.util.little_endian_to_u64x4
    low.portable.curve25519.from_bytes_loop mid.util.little_endian_to_u64x4_loop
    low.portable.curve25519.from_bytes_loop.body mid.util.little_endian_to_u64x4_loop.body
  rfl

@[step]
theorem portable_to_bytes_spec (w : Std.Array U64 4#usize) :
    low.portable.curve25519.to_bytes w ⦃ b => leNat b.val = wordsNat w.val ⦄ := by
  rw [to_bytes_eq]
  exact u64x4_to_le_spec w

@[step]
theorem portable_from_bytes_spec (b : Std.Array U8 32#usize) :
    low.portable.curve25519.from_bytes b ⦃ w => wordsNat w.val = leNat b.val ⦄ := by
  rw [from_bytes_eq]
  exact le_to_u64x4_spec b

/-- dalek's ladder, on the 32 little-endian bytes of the words. -/
@[step]
theorem curve25519_x25519_spec (res scalar point : Std.Array U64 4#usize) :
    low.portable.curve25519.curve25519_x25519 res scalar point ⦃ r =>
      wordsNat r.val = rfcx25519 (wordsNat scalar.val) (wordsNat point.val) ⦄ := by
  unfold low.portable.curve25519.curve25519_x25519
  step as ⟨u, hu⟩
  step as ⟨k, hk⟩
  step as ⟨m, hm⟩
  step as ⟨r, hr⟩
  rw [hr, ← hk, ← hu, ← dalekX25519_eq_rfcx25519]
  exact dalekX25519_eq k u m hm

/-- The base point's multiple, which runs on dalek on every CPU. -/
@[step]
theorem curve25519_x25519base_spec (res scalar : Std.Array U64 4#usize) :
    low.portable.curve25519.curve25519_x25519base res scalar ⦃ r =>
      wordsNat r.val = cpuX25519Base (wordsNat scalar.val) ⦄ := by
  unfold low.portable.curve25519.curve25519_x25519base
  step as ⟨k, hk⟩
  step as ⟨m, hm⟩
  step as ⟨r, hr⟩
  rw [hr, cpuX25519Base, ← hk, ← dalekX25519_eq_rfcx25519]
  exact dalekX25519_base_eq k m hm

end rind.portable
