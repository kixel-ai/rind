module
import Rind.CallBoundary
import Rind.Aarch64.Abi.MlDsa
import Rind.Aarch64.Generated.AesGcmShortLinked
import Rind.Aarch64.Generated.CompareLinked
import Rind.Aarch64.Generated.VgChaCha20Linked

run_meta rind.boundary.checkExemptions rind.boundary.exemptions `rind.aarch64.aapcs64_call

-- An axiom pin alone cannot detect extra constructors hidden in its type.
-- Check a binding from each of the three former tables.
open rind.aarch64 in
run_cmd do
  let deps ← Lean.Elab.Command.liftCoreM <| rind.checkSpecBoundary ``aapcs64_call.mldsa {}
  for other in [``compare16Call, ``chacha20_init_call, ``short192SealCall, ``short192OpenCall] do
    if deps.contains other then throwError "ML-DSA depends on unrelated binding {other}"
