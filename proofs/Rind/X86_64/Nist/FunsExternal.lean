module
public import Rind.X86_64.Nist.AssemblyExternal
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The rind functions the x86_64 NIST curve and ECDSA translation
(`Rind.X86_64.Nist.Funs`) leaves opaque, beyond its assembly boundary
(`Rind.X86_64.Nist.AssemblyExternal`) and `Rind.X86_64.Funs`. `admin/prove`
writes the aarch64 copy of this file by renaming the target. -/

namespace rind.x86_64.nist

end rind.x86_64.nist
