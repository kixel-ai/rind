module
public import Rind.X86_64.SlhDsaGlue
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The translated SLH-DSA calls the quote-checked hash models directly.
The two `ByteArray` bounds on `Params` are selected by the array type. -/

namespace rind.x86_64

/-- The quote-checked eight-way SHA-256 entry point used by SLH-DSA. -/
def low.x86_64.sha256x8.sha256_finish_x8 :
  Array Std.U32 8#usize → Slice (Slice Std.U8) → Array Std.U8 8#usize →
    Result (Array (Array Std.U8 32#usize) 8#usize) := SlhDsaGlue.sha256FinishX8

/-- Bind the quote-checked batch adapter to the translated 4-lane dispatch. -/
def mid.sha3.batch4 {OUT P : Std.Usize} :
    Slice (Array (Slice Std.U8) P) → Slice (Array Std.U8 OUT) →
      Result (Bool × Slice (Array Std.U8 OUT)) :=
  SlhDsaShake.batch SlhDsaGlue.keccak4x

/-- Bind the quote-checked batch adapter to the translated 8-lane dispatch. -/
def mid.sha3.batch8 {OUT P : Std.Usize} :
    Slice (Array (Slice Std.U8) P) → Slice (Array Std.U8 OUT) →
      Result (Bool × Slice (Array Std.U8 OUT)) :=
  SlhDsaShake.batch SlhDsaGlue.keccak8x

end rind.x86_64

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
