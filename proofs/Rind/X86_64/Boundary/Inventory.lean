module
import Rind.CallBoundary
import Rind.X86_64.Abi.Affine
import Rind.X86_64.Abi.ChaCha20
import Rind.X86_64.Abi.ChaCha20Poly1305
import Rind.X86_64.Abi.MlDsa
import Rind.X86_64.Abi.RsaMont
import Rind.X86_64.Abi.VaesCbc
import Rind.X86_64.Abi.VaesInit
import Rind.X86_64.Abi.VaesUpdate
import Rind.X86_64.Abi.VgAesCtr
import Rind.X86_64.Abi.VgChaCha20
import Rind.X86_64.Abi.VgChaCha20Poly1305
import Rind.X86_64.Abi.VgCurve25519
import Rind.X86_64.Abi.VgHmac
import Rind.X86_64.Abi.VgPoly1305
import Rind.X86_64.Abi.VgRsa
import Rind.X86_64.Abi.VgP256
import Rind.X86_64.Abi.VgP384
import Rind.X86_64.Abi.VgMlKem
import Rind.X86_64.Abi.Vpaes
import Rind.X86_64.Generated.CompareLinked
import Rind.X86_64.Generated.GhashLinked
import Rind.X86_64.Generated.VgChaCha20Linked

run_meta rind.boundary.checkExemptions rind.boundary.exemptions `rind.x86_64.sysv_x86_64_call

-- An axiom pin alone cannot detect extra constructors hidden in its type.
-- Check a binding from each other kind of family.
open rind.x86_64 in
run_cmd do
  let deps ← Lean.Elab.Command.liftCoreM <| rind.checkSpecBoundary ``sysv_x86_64_call.mldsa {}
  for other in [``compare16Call, ``chacha20_init_call, ``ghashCall] do
    if deps.contains other then throwError "ML-DSA depends on unrelated binding {other}"
