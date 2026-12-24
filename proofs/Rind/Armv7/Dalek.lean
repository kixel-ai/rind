module
public import Rind.Armv7.Curve25519.Funs
public import Rind.Dalek
public import ForHumans.Specs.Edwards
public import Proofs.Curve25519.Edwards.Basic
public import ForHumans.Specs.Representation.Edwards.Bits32Tables
import Proofs.Montgomery.MulClamped
import Proofs.Montgomery.MulBaseClamped
import Proofs.Edwards.Decompress
import Proofs.Edwards.Compress
import Proofs.Edwards.Neg
import Proofs.Edwards.MulBase
import Proofs.Edwards.VartimeDoubleScalarMulBasepoint
import Proofs.Scalar.FromBytesModOrder
import Proofs.Scalar.FromBytesModOrderWide
import Proofs.Scalar.FromCanonicalBytes
import Proofs.Scalar.Add
import Proofs.Scalar.Mul
@[expose] public section
open rind.armv7.curve25519
open Aeneas Aeneas.Std Result rind.spec
open Curve25519Dalek.scalar.Scalar (asNat_def)

/-!
# Beneficial AI Foundation's curve25519-dalek on armv7

`admin/prove dalek` compares the serial backend with precomputed tables
against the release rind builds. `TypesExternal` uses that translation's
Edwards point directly, including its `toPoint`. `FunsExternal` converts
scalars and optional scalars field by field. The step rules below give
rind's callers just the postconditions they need.
-/

/-- BAIF's invariant on extended coordinates and their 26-bit limbs. -/
def Curve25519Dalek.edwards.EdwardsPoint.«32bit-tables».Valid
    (P : Curve25519Dalek.edwards.EdwardsPoint.«32bit-tables») : Prop :=
  P.OnCurve ∧ P.IsBounded

namespace rind.armv7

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

/-! ## Ed25519 -/

/-- `CompressedEdwardsY::decompress`: the lenient decoding of the bytes, `y`
reduced mod p and a set sign bit on `x = 0` taken as `x = 0`. -/
@[step]
theorem dalek_decompress_spec (c : curve25519_dalek.edwards.CompressedEdwardsY) :
    curve25519_dalek.edwards.CompressedEdwardsY.decompress c ⦃ r =>
      r.map (·.toPoint) = curve25519.decodeLenient c.toVector ∧ ∀ P, r = some P → P.Valid ⦄ :=
  Curve25519Dalek.edwards.CompressedEdwardsY.«32bit-tables».decompress_spec c

/-- `EdwardsPoint::compress`: RFC 8032's encoding of the point. -/
@[step]
theorem dalek_compress_spec (P : curve25519_dalek.edwards.EdwardsPoint) (hP : P.Valid) :
    curve25519_dalek.edwards.EdwardsPoint.compress P ⦃ r =>
      r.toVector = curve25519.encode P.toPoint ⦄ :=
  Curve25519Dalek.edwards.«EdwardsPoint32bit-tables».compress_spec P hP.2 hP.1

/-- `Neg for EdwardsPoint`: the point's negation. -/
@[step]
theorem dalek_neg_spec (P : curve25519_dalek.edwards.EdwardsPoint) (hP : P.Valid) :
    curve25519_dalek.edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg P ⦃ r =>
      r.Valid ∧ r.toPoint = -P.toPoint ⦄ :=
  WP.spec_mono
    (Curve25519Dalek.edwards.EdwardsPoint.«32bit-tables».Insts.«CoreOpsArithNegEdwardsPoint32bit-tables».neg_spec
      P hP.2 hP.1) fun _ h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩

/-- `EdwardsPoint::mul_base`: the base point times a scalar below 2²⁵⁵. -/
@[step]
theorem dalek_mul_base_spec (s : curve25519_dalek.scalar.Scalar) (hs : s.bytes.asNat 8 < 2 ^ 255) :
    curve25519_dalek.edwards.EdwardsPoint.mul_base s ⦃ r =>
      r.Valid ∧ r.toPoint = s.bytes.asNat 8 • curve25519.basepoint ⦄ := by
  refine WP.spec_mono (Curve25519Dalek.edwards.«EdwardsPoint32bit-tables».mul_base_spec
    ⟨s.bytes⟩ (by rwa [asNat_def])) ?_
  intro r h
  exact ⟨⟨h.1, h.2.2⟩, by simpa only [asNat_def] using h.2.1⟩

/-- `EdwardsPoint::vartime_double_scalar_mul_basepoint`: `aA + bB`, for
scalars below 2²⁵⁵ and the base point `B`. -/
@[step]
theorem dalek_vartime_double_scalar_mul_basepoint_spec (a : curve25519_dalek.scalar.Scalar)
    (A : curve25519_dalek.edwards.EdwardsPoint) (b : curve25519_dalek.scalar.Scalar)
    (ha : a.bytes.asNat 8 < 2 ^ 255) (hA : A.Valid) (hb : b.bytes.asNat 8 < 2 ^ 255) :
    curve25519_dalek.edwards.EdwardsPoint.vartime_double_scalar_mul_basepoint a A b ⦃ r =>
      r.Valid ∧ r.toPoint = a.bytes.asNat 8 • A.toPoint + b.bytes.asNat 8 • curve25519.basepoint ⦄ := by
  refine WP.spec_mono
    (Curve25519Dalek.edwards.«EdwardsPoint32bit-tables».vartime_double_scalar_mul_basepoint_spec
      ⟨a.bytes⟩ A ⟨b.bytes⟩ (by rwa [asNat_def]) hA.2 hA.1 (by rwa [asNat_def])) ?_
  intro r h
  exact ⟨⟨h.1, h.2.2⟩, by simpa only [asNat_def] using h.2.1⟩

/-- `Scalar::from_bytes_mod_order`: the 32 bytes' number mod L. -/
@[step]
theorem dalek_from_bytes_mod_order_spec (bytes : Std.Array U8 32#usize) :
    curve25519_dalek.scalar.Scalar.from_bytes_mod_order bytes ⦃ r =>
      r.bytes.asNat 8 = bytes.asNat 8 % curve25519.L ⦄ := by
  unfold curve25519_dalek.scalar.Scalar.from_bytes_mod_order
  apply WP.spec_bind (Curve25519Dalek.scalar.Scalar.from_bytes_mod_order_spec bytes)
  intro r h
  rw [WP.spec_ok]
  simpa only [asNat_def] using h

/-- `Scalar::from_bytes_mod_order_wide`: the 64 bytes' number mod L. -/
@[step]
theorem dalek_from_bytes_mod_order_wide_spec (input : Std.Array U8 64#usize) :
    curve25519_dalek.scalar.Scalar.from_bytes_mod_order_wide input ⦃ r =>
      r.bytes.asNat 8 = input.asNat 8 % curve25519.L ⦄ := by
  unfold curve25519_dalek.scalar.Scalar.from_bytes_mod_order_wide
  apply WP.spec_bind (Curve25519Dalek.scalar.Scalar.from_bytes_mod_order_wide_spec input)
  intro r h
  rw [WP.spec_ok]
  simpa only [asNat_def] using h

/-- `Scalar::from_canonical_bytes`: the bytes, and whether their number is
below L. -/
@[step]
theorem dalek_from_canonical_bytes_spec (bytes : Std.Array U8 32#usize) :
    curve25519_dalek.scalar.Scalar.from_canonical_bytes bytes ⦃ r =>
      r.value.bytes = bytes ∧ (bytes.asNat 8 < curve25519.L → r.is_some = 1#u8) ∧
        (curve25519.L ≤ bytes.asNat 8 → r.is_some = 0#u8) ⦄ := by
  unfold curve25519_dalek.scalar.Scalar.from_canonical_bytes
  apply WP.spec_bind (Curve25519Dalek.scalar.Scalar.from_canonical_bytes_spec bytes)
  intro r h
  rw [WP.spec_ok]
  exact h.2

/-- `Mul for Scalar`: the product mod L. -/
@[step]
theorem dalek_scalar_mul_spec (a b : curve25519_dalek.scalar.Scalar) :
    curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulScalarScalar.mul a b ⦃ r =>
      r.bytes.asNat 8 = a.bytes.asNat 8 * b.bytes.asNat 8 % curve25519.L ⦄ := by
  unfold curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulScalarScalar.mul
  apply WP.spec_bind (Curve25519Dalek.scalar.Scalar.Insts.CoreOpsArithMulScalarScalar.mul_spec ⟨a.bytes⟩ ⟨b.bytes⟩)
  intro r h
  rw [WP.spec_ok]
  simpa only [asNat_def] using h

/-- `Add for Scalar`: the sum mod L, of scalars below L. -/
@[step]
theorem dalek_scalar_add_spec (a b : curve25519_dalek.scalar.Scalar) (ha : a.bytes.asNat 8 < curve25519.L)
    (hb : b.bytes.asNat 8 < curve25519.L) :
    curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithAddScalarScalar.add a b ⦃ r =>
      r.bytes.asNat 8 = (a.bytes.asNat 8 + b.bytes.asNat 8) % curve25519.L ⦄ := by
  unfold curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithAddScalarScalar.add
  apply WP.spec_bind (Curve25519Dalek.scalar.Scalar.Insts.CoreOpsArithAddScalarScalar.add_spec ⟨a.bytes⟩ ⟨b.bytes⟩
    (by rwa [asNat_def]) (by rwa [asNat_def]))
  intro r h
  rw [WP.spec_ok]
  simpa only [asNat_def] using h

end rind.armv7


/-! BAIF's external contracts. The iterator contract follows from the
slice iterator. The other two remain assumptions about Rust dependencies. -/

/-- info: 'RustAx.alloc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RustAx.alloc

/-- info: 'RustAx.subtle' depends on axioms: [propext, Classical.choice, Quot.sound, RustAx.subtle] -/
#guard_msgs in
#print axioms RustAx.subtle

/-- info: 'RustAx.zeroize' depends on axioms: [propext, Classical.choice, Quot.sound, RustAx.zeroize] -/
#guard_msgs in
#print axioms RustAx.zeroize
