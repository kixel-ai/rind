module
public import Rind.X86_64.AesOps.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.x86_64.aes

/-! `Rind.X86_64.AesOps.TypesExternal` has the types this translation leaves
opaque, since the GHASH tables there hold them. -/

end rind.x86_64.aes
