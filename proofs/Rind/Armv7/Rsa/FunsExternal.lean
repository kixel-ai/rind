module
public import Rind.Armv7.DerLink
public import Rind.Armv7.Funs
public import Rind.Armv7.Rsa.Types

-- quote: rind/src/low/arm/mont.rs|unsafe fn mul_nohw(
-- quote: rind/src/low/arm/mont.rs|unsafe fn mul_neon(
-- quote: rind/src/low/generic/wait_once.rs|    pub(crate) const fn new(placeholder: T)

@[expose] public section
open Aeneas Aeneas.Std Result rind.armv7.rsa
set_option linter.dupNamespace false

namespace rind.armv7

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

def privateComponentsOfDer :
    core.result.Result rind.der.high.rsa.Components rind.der.error.Error →
    core.result.Result high.rsa.Components error.Error
  | .Ok c => .Ok ⟨c.n, c.e, c.d, c.p, c.q, c.dp, c.dq, c.qi⟩
  | .Err e => .Err (errOfDer e)

/-- `rsa::private_components`, `Rind.Der`'s. -/
def high.rsa.private_components (der : Slice Std.U8) :
    Result (core.result.Result high.rsa.Components error.Error) := do
  let r ← rind.der.high.rsa.private_components der
  ok (privateComponentsOfDer r)

/-- `rsa::pkcs8_private_components`, `Rind.Der`'s. -/
def high.rsa.pkcs8_private_components (der : Slice Std.U8) :
    Result (core.result.Result high.rsa.Components error.Error) := do
  let r ← rind.der.high.rsa.pkcs8_private_components der
  ok (privateComponentsOfDer r)

/-- `rsa::pkcs8_private_components_encryption`, `Rind.Der`'s. -/
def high.rsa.pkcs8_private_components_encryption (der : Slice Std.U8) :
    Result (core.result.Result high.rsa.Components error.Error) := do
  let r ← rind.der.high.rsa.pkcs8_private_components_encryption der
  ok (privateComponentsOfDer r)

/-- `rsa::pkcs8_private_components_rsa_encryption`, `Rind.Der`'s. -/
def high.rsa.pkcs8_private_components_rsa_encryption (der : Slice Std.U8) :
    Result (core.result.Result high.rsa.Components error.Error) := do
  let r ← rind.der.high.rsa.pkcs8_private_components_rsa_encryption der
  ok (privateComponentsOfDer r)

/-- `Debug` for `asn1::Error`, reached only through `KeyFormatError`'s derived
`Debug`, which no proof calls. -/
opaque high.asn1.Error.Insts.CoreFmtDebug.fmt
  : high.asn1.Error → core.fmt.Formatter →
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

/-! The assembly boundary. `admin/prove` checks these calls against the Rust.

```rust
unsafe fn mul_nohw(z: &mut [u64], x: &[u64], y: &[u64], m: &[u64], n0: u64, num: usize) {
    // SAFETY: the caller supplies the lengths and n0 contains the required low word.
    unsafe {
        asm_call!(unsafe extern "C" bn_mul_mont_nohw(z.as_mut_ptr(), x.as_ptr(), y.as_ptr(), m.as_ptr(), &n0, num));
    }
}

unsafe fn mul_neon(
    _: HaveNeon,
    z: &mut [u64],
    x: &[u64],
    y: &[u64],
    m: &[u64],
    n0: u64,
    num: usize,
) {
    // SAFETY: as for mul_nohw, with the multiple of eight and the CPU token.
    unsafe {
        asm_call!(unsafe extern "C" bn_mul8x_mont_neon(z.as_mut_ptr(), x.as_ptr(), y.as_ptr(), m.as_ptr(), &n0, num))
    }
}

```
-/

opaque low.arm.mont.mul_nohw :
  Slice U64 → Slice U64 → Slice U64 → Slice U64 → U64 → Usize → Result (Slice U64)

opaque low.arm.mont.mul_neon :
  low.arm.cpu.HaveNeon → Slice U64 → Slice U64 → Slice U64 → Slice U64 → U64 → Usize → Result (Slice U64)

end rind.armv7

namespace rind.armv7.rsa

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

end rind.armv7.rsa
