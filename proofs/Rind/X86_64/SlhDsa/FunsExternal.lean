module
public import Rind.X86_64.SlhDsaGlue
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The translated SLH-DSA reads its SHAKE256 kernels and the eight-way
SHA-256 compression through `SlhDsaGlue`'s imports. The `ByteArray` bounds on
`Params` are selected by the array type. -/

namespace rind.x86_64.slhdsa

/-- Which of SLH-DSA's `Params` bounds on its two arrays is the one on `T`. -/
class mid.slhdsa.Params.ByteArrayOf (Self PK SK T : Type _) where
  /-- The bound on `T`. -/
  get : mid.slhdsa.Params Self PK SK → mid.util.ByteArray T

/-- The public key's bound. -/
instance mid.slhdsa.Params.ByteArrayOf.publicKey {Self PK SK : Type _} :
    mid.slhdsa.Params.ByteArrayOf Self PK SK PK := ⟨(·.utilByteArrayPublicKeyInst)⟩

/-- The private key's bound. -/
instance mid.slhdsa.Params.ByteArrayOf.secretKey {Self PK SK : Type _} :
    mid.slhdsa.Params.ByteArrayOf Self PK SK SK := ⟨(·.utilByteArraySecretKeyInst)⟩

/-- SLH-DSA's `Params` bound on the array of type `T`, resolved by type as
ML-DSA's `mid.mldsa.Params.utilByteArrayInst` is. -/
abbrev mid.slhdsa.Params.utilByteArrayInst {Self PK SK T : Type _}
    [b : mid.slhdsa.Params.ByteArrayOf Self PK SK T]
    (self : mid.slhdsa.Params Self PK SK) : mid.util.ByteArray T :=
  b.get self

end rind.x86_64.slhdsa
