module
public import Rind.X86_64.Curve25519.Funs
public import Rind.X86_64.Nist.Funs
public import Rind.X86_64.Rsa.Funs
public import Rind.X86_64.MlDsa.Funs
public import Rind.X86_64.SlhDsa.Funs
public import Rind.X86_64.AnyKey.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
The functions the x86_64 translation of the PKCS#8 loader for any signing key,
`Rind.X86_64.AnyKey.Funs`, leaves opaque beyond those its sibling families'
translations and the target's define: the object identifiers and the choice of
key type, which `Rind.Der` translates and proves, and ML-DSA's operations on
each parameter set, which `mldsa-real-params-proofs` will translate
(UPSTREAM.md, "Aeneas cannot translate an impl whose methods use the impl").
-/

namespace rind.x86_64.anykey
open rind.x86_64.curve25519 rind.x86_64.nist rind.x86_64.rsa rind.x86_64.mldsa rind.x86_64.slhdsa

def high.asn1.oid.id_ml_dsa_44 : Result high.asn1.ObjectId := do
  let r ← rind.der.high.asn1.oid.id_ml_dsa_44
  ok (oidOfDer r)

def high.asn1.oid.id_ml_dsa_65 : Result high.asn1.ObjectId := do
  let r ← rind.der.high.asn1.oid.id_ml_dsa_65
  ok (oidOfDer r)

def high.asn1.oid.id_ml_dsa_87 : Result high.asn1.ObjectId := do
  let r ← rind.der.high.asn1.oid.id_ml_dsa_87
  ok (oidOfDer r)

def high.asn1.oid.id_slh_dsa_sha2_128s : Result high.asn1.ObjectId := do
  let r ← rind.der.high.asn1.oid.id_slh_dsa_sha2_128s
  ok (oidOfDer r)

def high.asn1.oid.id_slh_dsa_sha2_128f : Result high.asn1.ObjectId := do
  let r ← rind.der.high.asn1.oid.id_slh_dsa_sha2_128f
  ok (oidOfDer r)

def high.asn1.oid.id_slh_dsa_sha2_192s : Result high.asn1.ObjectId := do
  let r ← rind.der.high.asn1.oid.id_slh_dsa_sha2_192s
  ok (oidOfDer r)

def high.asn1.oid.id_slh_dsa_sha2_192f : Result high.asn1.ObjectId := do
  let r ← rind.der.high.asn1.oid.id_slh_dsa_sha2_192f
  ok (oidOfDer r)

def high.asn1.oid.id_slh_dsa_sha2_256s : Result high.asn1.ObjectId := do
  let r ← rind.der.high.asn1.oid.id_slh_dsa_sha2_256s
  ok (oidOfDer r)

def high.asn1.oid.id_slh_dsa_sha2_256f : Result high.asn1.ObjectId := do
  let r ← rind.der.high.asn1.oid.id_slh_dsa_sha2_256f
  ok (oidOfDer r)

def high.asn1.oid.id_slh_dsa_shake_128s : Result high.asn1.ObjectId := do
  let r ← rind.der.high.asn1.oid.id_slh_dsa_shake_128s
  ok (oidOfDer r)

def high.asn1.oid.id_slh_dsa_shake_128f : Result high.asn1.ObjectId := do
  let r ← rind.der.high.asn1.oid.id_slh_dsa_shake_128f
  ok (oidOfDer r)

def high.asn1.oid.id_slh_dsa_shake_192s : Result high.asn1.ObjectId := do
  let r ← rind.der.high.asn1.oid.id_slh_dsa_shake_192s
  ok (oidOfDer r)

def high.asn1.oid.id_slh_dsa_shake_192f : Result high.asn1.ObjectId := do
  let r ← rind.der.high.asn1.oid.id_slh_dsa_shake_192f
  ok (oidOfDer r)

def high.asn1.oid.id_slh_dsa_shake_256s : Result high.asn1.ObjectId := do
  let r ← rind.der.high.asn1.oid.id_slh_dsa_shake_256s
  ok (oidOfDer r)

def high.asn1.oid.id_slh_dsa_shake_256f : Result high.asn1.ObjectId := do
  let r ← rind.der.high.asn1.oid.id_slh_dsa_shake_256f
  ok (oidOfDer r)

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

opaque mid.mldsa.MlDsa87.Insts.RindMidMldsaParamsArrayU82592ArrayU84896ArrayU84627.verify
  :
  mid.mldsa.Internal → mid.mldsa.VerifyingKey → Slice Std.U8 → Array
    Std.U8 64#usize → Slice Std.U8 → Result (core.result.Result Unit
    error.Error)

opaque mid.mldsa.MlDsa87.Insts.RindMidMldsaParamsArrayU82592ArrayU84896ArrayU84627.sign
  :
  mid.mldsa.Internal → Slice Std.U8 → mid.mldsa.Polys → Array Std.U8
    64#usize → Array Std.U8 32#usize → Result (core.result.Result (Array
    Std.U8 4627#usize) error.Error)

opaque mid.mldsa.MlDsa87.Insts.RindMidMldsaParamsArrayU82592ArrayU84896ArrayU84627.public_key_from_secret
  :
  mid.mldsa.Internal → Slice Std.U8 → Slice Std.U8 → mid.mldsa.Polys →
    Result (Bool × (Slice Std.U8) × mid.mldsa.Polys)

opaque mid.mldsa.MlDsa87.Insts.RindMidMldsaParamsArrayU82592ArrayU84896ArrayU84627.keygen
  :
  mid.mldsa.Internal → Array Std.U8 32#usize → Slice Std.U8 → Slice
    Std.U8 → mid.mldsa.Polys → Result ((Slice Std.U8) × (Slice Std.U8) ×
    mid.mldsa.Polys)

opaque mid.mldsa.MlDsa65.Insts.RindMidMldsaParamsArrayU81952ArrayU84032ArrayU83309.verify
  :
  mid.mldsa.Internal → mid.mldsa.VerifyingKey → Slice Std.U8 → Array
    Std.U8 64#usize → Slice Std.U8 → Result (core.result.Result Unit
    error.Error)

opaque mid.mldsa.MlDsa65.Insts.RindMidMldsaParamsArrayU81952ArrayU84032ArrayU83309.sign
  :
  mid.mldsa.Internal → Slice Std.U8 → mid.mldsa.Polys → Array Std.U8
    64#usize → Array Std.U8 32#usize → Result (core.result.Result (Array
    Std.U8 3309#usize) error.Error)

opaque mid.mldsa.MlDsa65.Insts.RindMidMldsaParamsArrayU81952ArrayU84032ArrayU83309.public_key_from_secret
  :
  mid.mldsa.Internal → Slice Std.U8 → Slice Std.U8 → mid.mldsa.Polys →
    Result (Bool × (Slice Std.U8) × mid.mldsa.Polys)

opaque mid.mldsa.MlDsa65.Insts.RindMidMldsaParamsArrayU81952ArrayU84032ArrayU83309.keygen
  :
  mid.mldsa.Internal → Array Std.U8 32#usize → Slice Std.U8 → Slice
    Std.U8 → mid.mldsa.Polys → Result ((Slice Std.U8) × (Slice Std.U8) ×
    mid.mldsa.Polys)

opaque mid.mldsa.MlDsa44.Insts.RindMidMldsaParamsArrayU81312ArrayU82560ArrayU82420.verify
  :
  mid.mldsa.Internal → mid.mldsa.VerifyingKey → Slice Std.U8 → Array
    Std.U8 64#usize → Slice Std.U8 → Result (core.result.Result Unit
    error.Error)

opaque mid.mldsa.MlDsa44.Insts.RindMidMldsaParamsArrayU81312ArrayU82560ArrayU82420.sign
  :
  mid.mldsa.Internal → Slice Std.U8 → mid.mldsa.Polys → Array Std.U8
    64#usize → Array Std.U8 32#usize → Result (core.result.Result (Array
    Std.U8 2420#usize) error.Error)

opaque mid.mldsa.MlDsa44.Insts.RindMidMldsaParamsArrayU81312ArrayU82560ArrayU82420.public_key_from_secret
  :
  mid.mldsa.Internal → Slice Std.U8 → Slice Std.U8 → mid.mldsa.Polys →
    Result (Bool × (Slice Std.U8) × mid.mldsa.Polys)

opaque mid.mldsa.MlDsa44.Insts.RindMidMldsaParamsArrayU81312ArrayU82560ArrayU82420.keygen
  :
  mid.mldsa.Internal → Array Std.U8 32#usize → Slice Std.U8 → Slice
    Std.U8 → mid.mldsa.Polys → Result ((Slice Std.U8) × (Slice Std.U8) ×
    mid.mldsa.Polys)

end rind.x86_64.anykey
