module
public import Rind.SpecTest.Framing
public import Rind.Mcu.RsaApi
@[expose] public section

/-!
# The 32-bit microcontroller's hand models of Rust code, run

This translation runs the RSA loader. It has an executable of its own, as
`Rind.SpecTest.PortableCheck` says. `proofs/docs/hand-models.md` lists which
request covers which model.
-/

open Aeneas Aeneas.Std Result rind.spec rind.spec.server

namespace rind.spec.mcuModel
open rind.mcu rind.mcu.rsa

deriving instance Repr for high.asn1.Error
deriving instance Repr for error.KeyFormatError
deriving instance Repr for error.Error

section
open high.signature.rsa

/-- The verification algorithms, in `rind::rsa::verify`'s order. -/
def algorithms : List VerificationAlgorithm := [
  verify.PKCS1_SHA256, verify.PKCS1_SHA384, verify.PKCS1_SHA512,
  verify.PSS_SHA256, verify.PSS_SHA384, verify.PSS_SHA512,
  verify.PSS_SHA256_ANY_SALT, verify.PSS_SHA384_ANY_SALT, verify.PSS_SHA512_ANY_SALT,
  verify.legacy.PKCS1_SHA1, verify.legacy.PKCS1_1024_SHA1, verify.legacy.PKCS1_1024_SHA256,
  verify.legacy.PKCS1_1024_SHA512, verify.legacy.PKCS1_3072_SHA384]

/-- A public key loaded, its PKCS#1 DER, and `signature` verified with it. -/
def rsa (load : Result (core.result.Result PublicKey error.Error))
    (algorithm : VerificationAlgorithm) (message signature : Slice U8) : Result String := do
  let key ← load
  match key with
  | .Err e => ok s!"0 {errorWord e}"
  | .Ok key =>
    -- Off the operating systems `from_key` encodes the key at once and keeps it.
    let der ← high.signature.Buffer.Insts.CoreConvertAsRefSliceU8.as_ref key.encoding.1
    let checked ← PublicKey.verify key algorithm message signature
    ok s!"1 {hexOf der} {verdict checked}"

end

def answer (args : List Arg) (_ : Bool) : Except String String := do
  match args with
  | .text "rsa-model" :: algorithm :: message :: signature :: key =>
    let some algorithm := algorithms[← nat algorithm]? | throw "no such algorithm"
    let load ← match key with
      | [.text "pkcs1", der] => pure (high.signature.rsa.PublicKey.from_pkcs1 (← slice der))
      | [.text "spki", der] => pure (high.signature.rsa.PublicKey.from_spki (← slice der))
      | [.text "components", n, e] =>
        pure (high.signature.rsa.PublicKey.from_components (T0 := Slice U8) ⟨ok⟩ ⟨← slice n, ← slice e⟩)
      | _ => throw "no such key"
    modelOutput id (rsa load algorithm (← slice message) (← slice signature))
  | _ => throw s!"no request {args.map Arg.asText}"

end rind.spec.mcuModel

open rind.spec in
def main := server.serve "mcu-check" mcuModel.answer
