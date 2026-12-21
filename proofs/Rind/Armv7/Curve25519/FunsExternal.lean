module
public import Rind.Armv7.Funs
public import Curve25519Dalek.Funs
public import Rind.Armv7.Curve25519.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.armv7.curve25519

/-! BAIF and rind translate `Scalar` and `CtOption` separately. Copy their
fields across that boundary, preserving failure and divergence. The byte
arrays and Edwards points already have the same type. -/

namespace curve25519_dalek
noncomputable section

def montgomery.MontgomeryPoint.mul_clamped :=
  Curve25519Dalek.montgomery.MontgomeryPoint.mul_clamped

def montgomery.MontgomeryPoint.mul_base_clamped :=
  Curve25519Dalek.montgomery.MontgomeryPoint.mul_base_clamped

def edwards.CompressedEdwardsY.decompress :=
  Curve25519Dalek.edwards.CompressedEdwardsY.decompress.«32bit-tables»

def edwards.EdwardsPoint.compress :=
  Curve25519Dalek.edwards.«EdwardsPoint32bit-tables».compress

def edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg :=
  Curve25519Dalek.edwards.EdwardsPoint.«32bit-tables».Insts.«CoreOpsArithNegEdwardsPoint32bit-tables».neg

def edwards.EdwardsPoint.mul_base (s : scalar.Scalar) :=
  Curve25519Dalek.edwards.«EdwardsPoint32bit-tables».mul_base ⟨s.bytes⟩

def edwards.EdwardsPoint.vartime_double_scalar_mul_basepoint
    (a : scalar.Scalar) (A : edwards.EdwardsPoint) (b : scalar.Scalar) :=
  Curve25519Dalek.edwards.«EdwardsPoint32bit-tables».vartime_double_scalar_mul_basepoint
    ⟨a.bytes⟩ A ⟨b.bytes⟩

namespace scalar.Scalar

def from_bytes_mod_order (bytes : Array Std.U8 32#usize) : Result Scalar := do
  let s ← Curve25519Dalek.scalar.Scalar.from_bytes_mod_order bytes
  ok ⟨s.bytes⟩

def from_bytes_mod_order_wide (bytes : Array Std.U8 64#usize) : Result Scalar := do
  let s ← Curve25519Dalek.scalar.Scalar.from_bytes_mod_order_wide bytes
  ok ⟨s.bytes⟩

def from_canonical_bytes (bytes : Array Std.U8 32#usize) : Result (subtle.CtOption Scalar) := do
  let r ← Curve25519Dalek.scalar.Scalar.from_canonical_bytes bytes
  ok ⟨⟨r.value.bytes⟩, r.is_some⟩

def Insts.CoreOpsArithMulScalarScalar.mul (a b : Scalar) : Result Scalar := do
  let s ← Curve25519Dalek.scalar.Scalar.Insts.CoreOpsArithMulScalarScalar.mul ⟨a.bytes⟩ ⟨b.bytes⟩
  ok ⟨s.bytes⟩

def Insts.CoreOpsArithAddScalarScalar.add (a b : Scalar) : Result Scalar := do
  let s ← Curve25519Dalek.scalar.Scalar.Insts.CoreOpsArithAddScalarScalar.add ⟨a.bytes⟩ ⟨b.bytes⟩
  ok ⟨s.bytes⟩

end scalar.Scalar
end
end curve25519_dalek

/-! Three getters whose bodies the translation does not reach: subtle's two
that its `From<CtOption<T>> for Option<T>`, which the translation reads from
subtle's source, calls, and dalek's `Scalar::as_bytes`. `admin/prove` fails
unless these quotes are still the source Cargo.lock pins:

```rust
    pub fn unwrap_u8(&self) -> u8 {
        self.0
    }

    pub fn is_some(&self) -> Choice {
        self.is_some
    }

    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.bytes
    }

```
-/

/-- `Choice::unwrap_u8`: its byte. -/
def subtle.Choice.unwrap_u8 (c : subtle.Choice) : Result Std.U8 := ok c

/-- `CtOption::is_some`: its `is_some` field. -/
def subtle.CtOption.impl.is_some {T : Type _} (o : subtle.CtOption T) : Result subtle.Choice :=
  ok o.is_some

/-- `Scalar::as_bytes`: its bytes. -/
def curve25519_dalek.scalar.Scalar.as_bytes (s : curve25519_dalek.scalar.Scalar) :
    Result (Array Std.U8 32#usize) :=
  ok s.bytes

end rind.armv7.curve25519
