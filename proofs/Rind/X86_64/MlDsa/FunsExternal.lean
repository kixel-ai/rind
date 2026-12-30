module
public import Rind.Core.Alloc
public import Rind.X86_64.MlDsa.AssemblyExternal
-- The slice inequality's lemma unfolds the trait default's unexposed body.
import all Aeneas.Std.Core.Cmp
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The functions the x86_64 ML-DSA translation leaves opaque, which it
reaches as the target's translation, `Rind.X86_64.FunsExternal`, and
`Rind.X86_64.MlDsa.AssemblyExternal` define them, in the namespace above its
own: SHA-3, random sources, constant-time compare and wipes, and the
polynomial routines. Here are the parameter sets' OIDs, which `Rind.Der`
translates, and the `ByteArray` trait-clause selector that disambiguates
ML-DSA's `Params` bounds. -/

namespace rind.x86_64.mldsa

def high.asn1.oid.id_ml_dsa_44 : Result high.asn1.ObjectId := do
  let r ← rind.der.high.asn1.oid.id_ml_dsa_44
  ok (oidOfDer r)

def high.asn1.oid.id_ml_dsa_65 : Result high.asn1.ObjectId := do
  let r ← rind.der.high.asn1.oid.id_ml_dsa_65
  ok (oidOfDer r)

def high.asn1.oid.id_ml_dsa_87 : Result high.asn1.ObjectId := do
  let r ← rind.der.high.asn1.oid.id_ml_dsa_87
  ok (oidOfDer r)

/-- Aeneas's explicit slice inequality, which this translation spells out and
    `admin/prove` drops for the target's dictionary, is that dictionary's
    default. -/
private theorem slice_ne_is_default {T U : Type _} (elem : core.cmp.PartialEq T U) :
    (rind.x86_64.Slice.Insts.CoreCmpPartialEqSlice elem).ne =
      core.cmp.PartialEq.ne.trait_default (rind.x86_64.Slice.Insts.CoreCmpPartialEqSlice elem) := rfl

/-- The same, for proofs, which cannot unfold the default's body. -/
theorem slice_ne_uses_default {T U : Type _} (elem : core.cmp.PartialEq T U) :
    (rind.x86_64.Slice.Insts.CoreCmpPartialEqSlice elem).ne =
      core.cmp.PartialEq.ne.trait_default (rind.x86_64.Slice.Insts.CoreCmpPartialEqSlice elem) :=
  slice_ne_is_default elem

/-- Which of ML-DSA's `Params` bounds on its three arrays is the one on `T`. -/
class mid.mldsa.Params.ByteArrayOf (Self PK SK Sig T : Type _) where
  /-- The bound on `T`. -/
  get : mid.mldsa.Params Self PK SK Sig → mid.util.ByteArray T

/-- The public key's bound. -/
instance mid.mldsa.Params.ByteArrayOf.publicKey {Self PK SK Sig : Type _} :
    mid.mldsa.Params.ByteArrayOf Self PK SK Sig PK := ⟨(·.utilByteArrayPublicKeyInst)⟩

/-- The private key's bound. -/
instance mid.mldsa.Params.ByteArrayOf.secretKey {Self PK SK Sig : Type _} :
    mid.mldsa.Params.ByteArrayOf Self PK SK Sig SK := ⟨(·.utilByteArraySecretKeyInst)⟩

/-- The signature's bound. -/
instance mid.mldsa.Params.ByteArrayOf.signature {Self PK SK Sig : Type _} :
    mid.mldsa.Params.ByteArrayOf Self PK SK Sig Sig := ⟨(·.utilByteArraySignatureInst)⟩

/-- ML-DSA's `Params` bound on the array of type `T`, by the name Aeneas gives
all three of its `ByteArray` bounds, which `admin/prove` renames apart in
`Types.lean`. Rust picks the bound by the array's type, and so does this:
the translation's functions take the three types as distinct variables, so
exactly one instance of `ByteArrayOf` applies to each use. See UPSTREAM.md,
"Aeneas emits duplicate trait-clause fields". -/
abbrev mid.mldsa.Params.utilByteArrayInst {Self PK SK Sig T : Type _}
    [b : mid.mldsa.Params.ByteArrayOf Self PK SK Sig T]
    (self : mid.mldsa.Params Self PK SK Sig) : mid.util.ByteArray T :=
  b.get self

end rind.x86_64.mldsa
