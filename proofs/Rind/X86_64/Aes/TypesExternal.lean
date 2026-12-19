module
public import Rind.X86_64.AesOps.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.x86_64.aes

/-- The token proving the CPU has AES-NI, PCLMULQDQ, SSSE3, and SSE4.1. -/
opaque low.x86_64.cpu.HaveAesHardware : Type

/-- The token proving the CPU has AVX and MOVBE besides `HaveAesHardware`'s,
which Vale's AES-GCM needs. -/
opaque low.x86_64.cpu.HaveAvxMovbeForAesGcm : Type

/-- The token proving the CPU has VAES and VPCLMULQDQ for AES-GCM. -/
opaque low.x86_64.cpu.HaveVaesAvx2ForAesGcm : Type

/-- The token proving the CPU has AVX-512 for AES-GCM. -/
opaque low.x86_64.cpu.HaveAvx512ForAesGcm : Type

/-- The AVX-512 feature token for pyca/verified-garbage's AES-GCM. -/
opaque low.x86_64.cpu.HaveAvx512ForVgAesGcm : Type

/-- The vpaes decryption schedule. -/
opaque low.x86_64.vpaes_x86_64.VpaesDecKey : Type

inductive low.x86_64.aes_gcm_vaes.Width where
  | Avx2 (token : low.x86_64.cpu.HaveVaesAvx2ForAesGcm)
  | Avx512 (token : low.x86_64.cpu.HaveAvx512ForAesGcm)

/-- The 16 consecutive blocks of the assembly table and its CPU token. -/
structure low.x86_64.aes_gcm_vaes.VaesKernel where
  htable : Fin 16 → BitVec 128
  width : low.x86_64.aes_gcm_vaes.Width

/-- pyca/verified-garbage's AES-GCM key context, which a key on Zen 5 makes on
its first long message, and the cell that holds it. -/
opaque low.x86_64.aes_gcm_vg.LazyVgKey : Type
structure low.x86_64.aes_gcm_vg.VgKey where
  ctx : BitVec 64 → BitVec 8
  rounds : Nat

end rind.x86_64.aes
