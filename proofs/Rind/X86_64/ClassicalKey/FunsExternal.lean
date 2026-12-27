module
public import Rind.X86_64.Curve25519.Funs
public import Rind.X86_64.Nist.Funs
public import Rind.X86_64.Rsa.Funs
public import Rind.X86_64.ClassicalKey.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
The function the x86_64 translation of the PKCS#8 loader for any signing key,
in a build without ML-DSA and SLH-DSA, `Rind.X86_64.ClassicalKey.Funs`, leaves
opaque: the choice of key type, which `Rind.Der` translates and proves.
-/

namespace rind.x86_64.classicalkey
open rind.x86_64.curve25519 rind.x86_64.nist rind.x86_64.rsa

/-- A `KeyType` of `Rind.Der`'s, as this translation's. -/
def keyTypeOfDer : rind.der.high.signature.any.KeyType → high.signature.any.KeyType
  | .EcdsaP256 => .EcdsaP256
  | .EcdsaP384 => .EcdsaP384
  | .EcdsaP521 => .EcdsaP521
  | .Ed25519 => .Ed25519
  | .Rsa => .Rsa
  | .MlDsa44 => .MlDsa44
  | .MlDsa65 => .MlDsa65
  | .MlDsa87 => .MlDsa87
  | .SlhDsaSha2_128s => .SlhDsaSha2_128s
  | .SlhDsaSha2_128f => .SlhDsaSha2_128f
  | .SlhDsaSha2_192s => .SlhDsaSha2_192s
  | .SlhDsaSha2_192f => .SlhDsaSha2_192f
  | .SlhDsaSha2_256s => .SlhDsaSha2_256s
  | .SlhDsaSha2_256f => .SlhDsaSha2_256f
  | .SlhDsaShake128s => .SlhDsaShake128s
  | .SlhDsaShake128f => .SlhDsaShake128f
  | .SlhDsaShake192s => .SlhDsaShake192s
  | .SlhDsaShake192f => .SlhDsaShake192f
  | .SlhDsaShake256s => .SlhDsaShake256s
  | .SlhDsaShake256f => .SlhDsaShake256f

/-- `any::key_type`, `Rind.Der`'s, which reads the document's algorithm. -/
def high.signature.any.key_type (der : Slice Std.U8) :
    Result (core.result.Result high.signature.any.KeyType error.Error) := do
  let r ← rind.der.high.signature.any.key_type der
  match r with
  | .Ok t => ok (.Ok (keyTypeOfDer t))
  | .Err e => ok (.Err (errOfDer e))

end rind.x86_64.classicalkey
