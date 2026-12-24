module
public import Rind.Mcu.Funs
public import Rind.Mcu.Rsa.Types
@[expose] public section
open Aeneas Aeneas.Std Result rind.mcu.rsa
set_option linter.dupNamespace false

/-! The functions the MCU RSA translation leaves opaque, beside the
hashes, compares, and entry guard from `Rind.Mcu.Funs`: RSA's DER key
decoding from `Rind.Der`, and the value barrier on the 32-bit limbs, which the
target's translation does not reach. `admin/prove` checks the barrier's quote
against the source:

```rust
        fn opaque_u32(mut v: u32) -> u32 {
            // SAFETY: the assembly is empty, so it reads, writes, and
            // clobbers nothing but returns `v` in the register it took it in.
            unsafe {
                core::arch::asm!("/* {0} */", inout(reg) v, options(pure, nomem, nostack, preserves_flags));
            }
            v
        }

```
-/

namespace rind.mcu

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

/-- `Debug` for `asn1::Error`, reached only through `KeyFormatError`'s derived
`Debug`, which no proof calls. -/
opaque high.asn1.Error.Insts.CoreFmtDebug.fmt
  : high.asn1.Error → core.fmt.Formatter →
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

end rind.mcu

namespace rind.mcu.rsa

/-- `low::ct::opaque_u32`, `low::ct::opaque_u64`'s barrier on a 32-bit word,
which the Montgomery products' borrows run: the identity. -/
def low.ct.opaque_u32 (x : Std.U32) : Result Std.U32 :=
  ok x

/-- `Opaque for u32`'s method, through `low::ct::opaque_u32`. -/
def U32.Insts.RindLowCtOpaque.opaque (self : Std.U32) : Result Std.U32 :=
  low.ct.opaque_u32 self

/- The encoder's Type instances carry Debug, which encoding never calls. -/
opaque high.asn1.Integer.Insts.CoreFmtDebug.fmt :
  high.asn1.Integer → core.fmt.Formatter →
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

opaque high.asn1.pkix.RSAPublicKey.Insts.CoreFmtDebug.fmt :
  high.asn1.pkix.RSAPublicKey → core.fmt.Formatter →
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

end rind.mcu.rsa
