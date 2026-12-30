module
public import Rind.X86_64.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.x86_64

/-- The token proving the CPU has VAES and AVX2 for pyca/verified-garbage's
AES-CTR and rind's AES-CBC decryption. -/
opaque low.x86_64.cpu.HaveVaesForAes : Type

/-- The token proving the CPU has AES-NI, PCLMULQDQ, SSSE3, and SSE4.1. -/
opaque low.x86_64.cpu.HaveAesHardware : Type

/-- The token proving the CPU has AVX and MOVBE besides `HaveAesHardware`'s,
which Vale's AES-GCM needs. -/
opaque low.x86_64.cpu.HaveAvxMovbeForAesGcm : Type

/-- The token proving the CPU has VAES and VPCLMULQDQ for AES-GCM. -/
opaque low.x86_64.cpu.HaveVaesAvx2ForAesGcm : Type

/-- The token proving the CPU has AVX-512 for AES-GCM. -/
opaque low.x86_64.cpu.HaveAvx512ForAesGcm : Type

end rind.x86_64
