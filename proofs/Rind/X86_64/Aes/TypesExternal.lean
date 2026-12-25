module
public import Rind.X86_64.AesOps.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.x86_64.aes

/-- The AVX-512 feature token for pyca/verified-garbage's AES-GCM. -/
opaque low.x86_64.cpu.HaveAvx512ForVgAesGcm : Type

/-- pyca/verified-garbage's AES-GCM key context. -/
structure low.x86_64.aes_gcm_vg.VgKey where
  ctx : BitVec 64 → BitVec 8
  rounds : Nat

end rind.x86_64.aes
