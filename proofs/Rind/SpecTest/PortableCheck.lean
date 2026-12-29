module
public import Rind.SpecTest.Framing
public import Rind.Portable.HmacDispatch
public import Rind.Portable.AesQuicDispatch
public import Rind.Portable.Kdf.Funs
@[expose] public section

/-!
# The portable hand models of Rust code, run

Each request runs the models as a caller of rind's API does, through the
translated code between them, and answers every result and every buffer the
call may write. Aeneas names some instances alike in every target's
translation, so no two of those link into one executable, and this one has its
own. `proofs/docs/hand-models.md` lists which request covers which model.
-/

open Aeneas Aeneas.Std Result rind.spec rind.spec.server

namespace rind.spec.portableModel

section
open rind.portable rind.portable.symmetric

deriving instance Repr for high.asn1.Error
deriving instance Repr for error.KeyFormatError
deriving instance Repr for error.Error

def hmacOf : String → Except String high.hmac.Algorithm
  | "sha1" => pure .HMAC_SHA1
  | "sha256" => pure .HMAC_SHA256
  | "sha384" => pure .HMAC_SHA384
  | "sha512" => pure .HMAC_SHA512
  | s => throw s!"no HMAC-{s}"

def digestHex {H O S : Type} (a : high.digest.Algorithm H O S) (d : O) : Result String := do
  let s ← high.digest.Digest.Insts.CoreConvertAsRefSliceU8.as_ref a d
  ok (hexOf s)

def rawDigestHex (d : high.digest.RawDigest) : Result String := do
  let s ← high.digest.RawDigest.Insts.CoreConvertAsRefSliceU8.as_ref d
  ok (hexOf s)

def digestTyped {H O S : Type} (a : high.digest.Algorithm H O S) (head : Slice U8)
    (tail : List (Slice U8)) : Result String := do
  let once ← high.digest.digest a head
  let c ← high.digest.Context.new a
  let c ← (head :: tail).foldlM (high.digest.Context.update a) c
  let (all, c) ← high.digest.Context.finish_reset a c
  let c ← tail.foldlM (high.digest.Context.update a) c
  let rest ← high.digest.Context.finish a c
  let answers ← [once, all, rest].mapM (digestHex a)
  ok (String.intercalate " " answers)

def digestOf : String → Except String (Slice U8 → List (Slice U8) → Result String)
  | "md5" => pure (digestTyped high.digest.Md5.Insts.RindHighDigestAlgorithmArrayU816Md5Context)
  | "sha1" => pure (digestTyped high.digest.Sha1.Insts.RindHighDigestAlgorithmArrayU820Sha1Context)
  | "sha256" => pure (digestTyped high.digest.Sha256.Insts.RindHighDigestAlgorithmArrayU832Sha256Context)
  | "sha384" => pure (digestTyped high.digest.Sha384.Insts.RindHighDigestAlgorithmArrayU848Sha384Context)
  | "sha512" => pure (digestTyped high.digest.Sha512.Insts.RindHighDigestAlgorithmArrayU864Sha512Context)
  | "sha512_256" => pure (digestTyped high.digest.Sha512_256.Insts.RindHighDigestAlgorithmArrayU832Sha512_256Context)
  | "sha3_256" => pure (digestTyped high.digest.Sha3_256.Insts.RindHighDigestAlgorithmArrayU832Sha3Context13632)
  | "sha3_384" => pure (digestTyped high.digest.Sha3_384.Insts.RindHighDigestAlgorithmArrayU848Sha3Context10448)
  | "sha3_512" => pure (digestTyped high.digest.Sha3_512.Insts.RindHighDigestAlgorithmArrayU864Sha3Context7264)
  | s => throw s!"no digest {s}"

/-- `head` signed and `tag` verified against it at once, `head` and `tail`
streamed, then `tail` streamed on after the reset and in an earlier clone. -/
def hmac (a : high.hmac.Algorithm) (key tag head : Slice U8) (tail : List (Slice U8)) :
    Result String := do
  let key ← high.hmac.Key.new a key
  let once ← high.hmac.sign key head
  let checked ← high.hmac.verify key head tag
  let c ← high.hmac.Context.with_key key
  let c ← (head :: tail).foldlM high.hmac.Context.update c
  let copy ← high.hmac.Streaming.Insts.CoreCloneClone.clone c
  let (all, c) ← high.hmac.Context.sign_reset c
  let c ← tail.foldlM high.hmac.Context.update c
  let rest ← high.hmac.Context.sign c
  let copy ← tail.foldlM high.hmac.Context.update copy
  let on ← high.hmac.Context.sign copy
  let answers ← [once, all, rest, on].mapM rawDigestHex
  ok s!"{verdict checked} {String.intercalate " " answers}"

/-- The header-protection statics, in the order `hand.rs` lists them. -/
def quicAlgorithms : List aead.quic.Algorithm := [aead.quic.AES_128, aead.quic.AES_256, aead.quic.CHACHA20]

/-- QUIC's header protection, whose key may be any length. -/
def quicMask (algorithm : aead.quic.Algorithm) (key : Slice U8) (sample : Std.Array U8 16#usize) :
    Result String := do
  let key ← aead.quic.HeaderProtectionKey.new algorithm key
  match key with
  | .Ok key =>
    let mask ← aead.quic.HeaderProtectionKey.mask key sample
    ok s!"1 {hexOf mask.to_slice}"
  | .Err e => ok s!"0 {errorWord e}"

end

section
open rind.portable rind.portable.kdf

/-- HKDF into `out`, then into a QUIC header key, which masks `sample`. -/
def hkdf (a : high.hmac.Algorithm) (salt ikm : Slice U8) (info : Slice (Slice U8)) (out : Slice U8)
    (sample : Std.Array U8 16#usize) : Result String := do
  let salt ← high.hkdf.Salt.new a salt
  let prk ← high.hkdf.Salt.extract salt ikm
  let (r, out) ← high.hkdf.Prk.fill prk info out
  let key ← high.hkdf.Prk.expand SharedStaticAlgorithm.Insts.RindHighHkdfKeyTypeHeaderProtectionKey
    prk info symmetric.aead.quic.CHACHA20
  let mask ← symmetric.aead.quic.HeaderProtectionKey.mask key sample
  ok s!"{verdict r} {hexOf out} {hexOf mask.to_slice}"

/-- PBKDF2 into `out`, then checked against `tag`. The key skips `Secret::new`,
whose choice of verified-garbage's routine the translation leaves opaque. -/
def pbkdf2 (a : high.hmac.Algorithm) (iterations : U32) (password salt out tag : Slice U8) :
    Result String := do
  let key ← high.hmac.Key.new a password
  let key := high.pbkdf2.Keyed.Rind key
  let (r, out) ← high.pbkdf2.Secret.derive key iterations salt out
  let checked ← high.pbkdf2.Secret.verify key iterations salt tag
  ok s!"{verdict r} {hexOf out} {verdict checked}"

end

/-! ## The requests -/

def u32 (arg : Arg) : Except String U32 := do
  let n ← nat arg
  if n < 2 ^ 32 then return ⟨BitVec.ofNat 32 n⟩ else throw s!"{n} is not a u32"

/-- A buffer of the length `arg` names, holding what no call writes. -/
def buffer (arg : Arg) : Except String (Slice U8) := do
  let n ← nat arg
  if n > 16385 then throw s!"no {n}-byte buffer"
  coreModel.asSlice (List.replicate n 0xa5#u8)

def answer (args : List Arg) (_ : Bool) : Except String String := do
  match args with
  | .text "digest-model" :: a :: head :: tail =>
    modelOutput id ((← digestOf a.asText) (← slice head) (← tail.mapM slice))
  | .text "hmac-model" :: a :: key :: tag :: head :: tail =>
    modelOutput id (hmac (← hmacOf a.asText) (← slice key) (← slice tag) (← slice head)
      (← tail.mapM slice))
  | .text "hkdf-model" :: a :: salt :: ikm :: len :: sample :: info =>
    modelOutput id (hkdf (← hmacOf a.asText) (← slice salt) (← slice ikm)
      (← coreModel.asSlice (← info.mapM slice)) (← buffer len) (← arrayN 16#usize sample))
  | [.text "pbkdf2-model", a, iterations, password, salt, len, tag] =>
    modelOutput id (pbkdf2 (← hmacOf a.asText) (← u32 iterations) (← slice password)
      (← slice salt) (← buffer len) (← slice tag))
  | [.text "hp-model", algorithm, key, sample] =>
    let some algorithm := quicAlgorithms[← nat algorithm]? | throw "no such algorithm"
    modelOutput id (quicMask algorithm (← slice key) (← arrayN 16#usize sample))
  | _ => throw s!"no request {args.map Arg.asText}"

end rind.spec.portableModel

open rind.spec in
def main := server.serve "portable-check" portableModel.answer
