module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
The external types left opaque by `Rind.X86_64.Curve448`:
- `high.asn1.Error`: referenced only by `error.Error`'s `Asn1` variant.
- `low.entry.Entry`: the FPU/AVX state guard.
- `mid.sha3.Sponge` and `mid.sha3.SqueezingSponge`: modeled functionally by the
  absorbed byte stream (whose implementation is proven against `rind.spec.sponge`
  in `Rind.X86_64.Sha3`).
-/

namespace rind.x86_64.curve448

opaque high.asn1.Error : Type

structure low.entry.Entry where

structure mid.sha3.Sponge (R : Std.Usize) (PAD : Std.U8) where
  absorbed : List Byte

structure mid.sha3.SqueezingSponge (R : Std.Usize) where
  pad : Byte
  absorbed : List Byte
  squeezed : Nat

end rind.x86_64.curve448
