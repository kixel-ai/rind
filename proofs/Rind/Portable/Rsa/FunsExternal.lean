module
public import Rind.Portable.DerLink
public import Rind.Portable.Funs
public import Rind.Portable.Rsa.Types

-- quote: rind/src/low/generic/wait_once.rs|    pub(crate) const fn new(placeholder: T)

@[expose] public section
open Aeneas Aeneas.Std Result rind.portable.rsa
set_option linter.dupNamespace false

/-! The functions the portable RSA translation leaves opaque, beside the
hashes, compares, and entry guard from `Rind.Portable.Funs`: RSA's DER key
decoding from `Rind.Der`. -/

namespace rind.portable

/-- An RSA modulus and exponent `Rind.Der` decoded, as this translation's
result: the same slices. -/
def componentsOfDer :
    core.result.Result (Slice Std.U8 × Slice Std.U8) rind.der.error.Error →
    core.result.Result (Slice Std.U8 × Slice Std.U8) error.Error
  | .Ok p => .Ok p
  | .Err e => .Err (errOfDer e)

/-- `rsa::pkcs1_components`, `Rind.Der`'s. -/
def high.rsa.pkcs1_components (der : Slice Std.U8) :
    Result (core.result.Result (Slice Std.U8 × Slice Std.U8) error.Error) := do
  let r ← rind.der.high.rsa.pkcs1_components der
  ok (componentsOfDer r)

/-- `rsa::spki_components`, `Rind.Der`'s. -/
def high.rsa.spki_components (der : Slice Std.U8) :
    Result (core.result.Result (Slice Std.U8 × Slice Std.U8) error.Error) := do
  let r ← rind.der.high.rsa.spki_components der
  ok (componentsOfDer r)

/-- `rsa::spki_components_encryption`, `Rind.Der`'s. -/
def high.rsa.spki_components_encryption (der : Slice Std.U8) :
    Result (core.result.Result (Slice Std.U8 × Slice Std.U8) error.Error) := do
  let r ← rind.der.high.rsa.spki_components_encryption der
  ok (componentsOfDer r)

/-- `Debug` for `asn1::Error`, reached only through `KeyFormatError`'s derived
`Debug`, which no proof calls. -/
opaque high.asn1.Error.Insts.CoreFmtDebug.fmt
  : high.asn1.Error → core.fmt.Formatter →
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

end rind.portable

namespace rind.portable.rsa

/-- `WaitOnce::new`, an empty cell holding `placeholder`:

```rust
    pub(crate) const fn new(placeholder: T) -> Self {
        Self {
            state: AtomicU32::new(EMPTY),
            value: UnsafeCell::new(placeholder),
        }
    }

```
-/
def low.generic.wait_once.WaitOnce.new {T : Type} (placeholder : T) :
    Result (low.generic.wait_once.WaitOnce T) :=
  ok ⟨placeholder⟩

end rind.portable.rsa
