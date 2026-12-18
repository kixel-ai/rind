module
public import Rind.X86_64.P448.Types
public import Rind.X86_64.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
The external types left opaque by `Rind.X86_64.Curve448`:
- `low.entry.Entry`: the FPU/AVX state guard.
- `mid.sha3.Sponge` and `mid.sha3.SqueezingSponge`: modeled functionally by the
  absorbed byte stream (whose implementation is proven against `rind.spec.sponge`
  in `Rind.X86_64.Sha3`).
-/

namespace rind.x86_64.curve448

structure low.entry.Entry where

structure mid.sha3.Sponge (R : Std.Usize) (PAD : Std.U8) where
  absorbed : List Byte

structure mid.sha3.SqueezingSponge (R : Std.Usize) where
  pad : Byte
  absorbed : List Byte
  squeezed : Nat

end rind.x86_64.curve448
