module
public import Rind.X86_64.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.x86_64

/-- The token proving the CPU has VAES and AVX2 for pyca/verified-garbage's
AES-CTR. -/
opaque low.x86_64.cpu.HaveVaesForVgAesCtr : Type

/-- The token proving the CPU has VAES and AVX2 for rind's AES-CBC decryption. -/
opaque low.x86_64.cpu.HaveVaesForAesCbc : Type

opaque low.x86_64.vpaes_x86_64.VpaesKey : Type

end rind.x86_64
