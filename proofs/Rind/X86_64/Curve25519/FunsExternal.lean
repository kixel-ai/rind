module
public import Rind.RistrettoSelect
public import Rind.X86_64.Funs
public import Rind.X86_64.Curve25519.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
The functions the x86_64 Curve25519 translation, `Rind.X86_64.Curve25519.Funs`,
leaves opaque beyond those the target's translation and
`Rind.X86_64.FunsExternal` define, in the namespace above its own, where they
keep the target's names: the ristretto255 row merge, through `Rind.RistrettoSelect`'s
quoted model. `admin/prove` writes the aarch64 copy by renaming the target.
-/

namespace rind.x86_64

open rind.x86_64.curve25519

abbrev mid.edwards25519.merge_row := rind.ristretto.mergeRow

end rind.x86_64
