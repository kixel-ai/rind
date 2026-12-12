module
public import Rind.X86_64.SlhDsa.AssemblyExternal
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The functions the x86_64 SLH-DSA translation leaves opaque, which it
reaches as the target's translation, `Rind.X86_64.FunsExternal`, and
`Rind.X86_64.SlhDsa.AssemblyExternal` define them, in the namespace above its
own: SHA-2, SHA-3, random sources, constant-time compare and wipes, and the
multi-lane hash glue. Here is the `ByteArray` trait-clause selector that
disambiguates SLH-DSA's `Params` bounds. -/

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
