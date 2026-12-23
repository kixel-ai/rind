module
public import Rind.SpecTest.Framing
public import Rind.Mcu.AeadVec
public import Rind.Mcu.RsaDispatch
@[expose] public section

/-!
# The 32-bit microcontroller's hand models of Rust code, run

Only this translation holds an AEAD whose cipher is Rust throughout, and its
RSA loader also runs `Buffer::write`. It has an executable of its own, as
`Rind.SpecTest.PortableCheck` says. `proofs/docs/hand-models.md` lists which
request covers which model.
-/

open Aeneas Aeneas.Std Result rind.spec rind.spec.server

namespace rind.spec.mcuModel
open rind.mcu rind.mcu.rsa

deriving instance Repr for high.asn1.Error
deriving instance Repr for error.KeyFormatError
deriving instance Repr for error.Error

/-- An open's result and the bytes it leaves before the tag. -/
def opened (r : core.result.Result (Slice U8) error.Error × Slice U8) : String :=
  s!"{outcome hexOf r.1} {hexOf r.2}"

/-- `message` sealed with its tag apart and appended, then `sealed` opened
with its last 16 bytes as the tag, in place and apart. -/
def aead (key aad message sealed : Slice U8) (nonce : Std.Array U8 12#usize) : Result String := do
  let key ← aead.Key.new aead.CHACHA20_POLY1305 key
  match key with
  | .Err e => ok s!"0 {errorWord e}"
  | .Ok key =>
    let nonce := aead.Nonce.assume_unique_for_key nonce
    let (tag, body) ← aead.Key.seal_in_place_separate_tag key nonce aad message
    let (appended, whole) ← aead.Key.seal_in_place_append_tag VecAsMut VecExtend key nonce aad
      (coreModel.asVec message)
    let inPlace ← aead.Key.open_in_place key nonce aad sealed
    let body' := sealed.val.take (sealed.length - 16)
    let tag' := coreModel.array 16#usize (sealed.val.drop (sealed.length - 16))
    let apart ← aead.Key.open_in_place_separate_tag key nonce aad ⟨tag'⟩
      (Slice.from body' (by have := sealed.property; simp [body']; omega))
    ok (String.intercalate " " [outcome (fun t => hexOf t.bytes.to_slice) tag, hexOf body,
      verdict appended, hexOf whole.deref, opened inPlace, opened apart])

/-- XChaCha20-Poly1305's open. Its seal draws a nonce, so nothing here runs it. -/
def xchacha (key : Std.Array U8 32#usize) (nonce : Std.Array U8 24#usize) (aad sealed : Slice U8) :
    Result String := do
  let key ← aead.RandomizedNonceKey.new key
  let result ← aead.RandomizedNonceKey.open_in_place key (aead.RandomNonce.from nonce) aad sealed
  ok (opened result)

section
open high.signature.rsa

/-- The verification statics, in `rind::rsa::verify`'s order. -/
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
    -- `from_key` runs the same `write` but keeps none of what it wrote.
    let der ← high.signature.Buffer.write 1088#usize (high.rsa.VerifyingKey.to_pkcs1_der key.key)
    let der ← match der with
      | .Ok der => high.signature.Buffer.Insts.CoreConvertAsRefSliceU8.as_ref der
      | .Err _ => fail .panic
    let checked ← PublicKey.verify key algorithm message signature
    ok s!"1 {hexOf der} {verdict checked}"

end

def answer (args : List Arg) (_ : Bool) : Except String String := do
  match args with
  | [.text "aead-model", key, nonce, aad, message, sealed] =>
    modelOutput id (aead (← slice key) (← slice aad) (← slice message) (← slice sealed)
      (← arrayN 12#usize nonce))
  | [.text "xchacha-model", key, nonce, aad, sealed] =>
    modelOutput id (xchacha (← arrayN 32#usize key) (← arrayN 24#usize nonce) (← slice aad)
      (← slice sealed))
  | .text "rsa-model" :: algorithm :: message :: signature :: key =>
    let some algorithm := algorithms[← nat algorithm]? | throw "no such algorithm"
    let load ← match key with
      | [.text "pkcs1", der] => pure (high.signature.rsa.PublicKey.from_pkcs1 (← slice der))
      | [.text "spki", der] => pure (high.signature.rsa.PublicKey.from_spki (← slice der))
      | [.text "components", n, e] =>
        pure (high.signature.rsa.PublicKey.from_components (← slice n) (← slice e))
      | _ => throw "no such key"
    modelOutput id (rsa load algorithm (← slice message) (← slice signature))
  | _ => throw s!"no request {args.map Arg.asText}"

end rind.spec.mcuModel

open rind.spec in
def main := server.serve "mcu-check" mcuModel.answer
