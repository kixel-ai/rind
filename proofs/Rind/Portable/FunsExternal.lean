module
public import Aeneas
public import Curve25519Dalek.Funs
public import Rind.Hide
public import Rind.Portable.Types
public import Rind.Portable.Compare
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
The functions the portable translation leaves opaque, beside the compares
`Rind.Portable.Compare` models. No proof assumes anything about them beyond
what each theorem takes as a hypothesis.
-/

namespace rind.portable

/-! SHA-1's block function, whose contract `Rind.Portable.ShaBlocks` states as
a hypothesis. -/

opaque low.generic.sha1.sha1_compress_blocks
  : Array Std.U32 5#usize → Slice Std.U8 → Result (Array Std.U32 5#usize)

/-- `low::ct::opaque_u64`, the value barrier `low::ct::opaque` runs: an empty
inline assembly block, or `core::hint::black_box` where rind has none, that
hides its operand from the compiler and returns it unchanged, so the identity
here. -/
def low.ct.opaque_u64 (x : Std.U64) : Result Std.U64 :=
  ok x

/-- `low::ct::opaque_u32`, `opaque_u64`'s barrier on a 32-bit word, which the
ML-KEM reduction's sign mask runs: the identity. -/
def low.ct.opaque_u32 (x : Std.U32) : Result Std.U32 :=
  ok x

/-! The entry guard, which reads no input. -/

opaque low.entry.Entry.new_secret : Result low.entry.Entry

/-- Whether an entry guard is held, which a debug build asserts. -/
opaque low.entry.Entry.assert_held : Result Unit

opaque low.entry.Entry.new_public : Result low.entry.Entry

/-! AES, which no proof covers on this backend. -/

opaque mid.aes.Aes.new
  : cipher.Algorithm → Slice Std.U8 → Result (core.result.Result mid.aes.Aes error.Error)

opaque mid.aes.Aes.encrypt_block
  : mid.aes.Aes → Array Std.U8 16#usize → Result (Array Std.U8 16#usize)

opaque mid.aes.Aes.header_protection_mask
  : mid.aes.Aes → Array Std.U8 16#usize → Result (Array Std.U8 5#usize)

/-- `low::generic::hide::hide`, the barrier MD5's steps run, which
`Rind.Hide` models. -/
abbrev low.generic.hide.hide := rind.hide

/-- `ZeroableRef::new`: its value, as `low.generic.zeroise.ZeroableRef` models
it. -/
def low.generic.zeroise.ZeroableRef.new {T : Type} (value : T) :
    Result (low.generic.zeroise.ZeroableRef T) :=
  ok value

/-! The NIST curves share the agreement enum but lie outside the X25519 proof. -/

opaque high.agreement.p256Agree : high.agreement.Agree high.curve.P256 mid.p256.PrivateKey := by
  constructor <;> first | exact default | exact ⟨default⟩

opaque high.agreement.p384Agree : high.agreement.Agree high.curve.P384 mid.p384.PrivateKey := by
  constructor <;> first | exact default | exact ⟨default⟩

opaque high.agreement.p521Agree : high.agreement.Agree high.curve.P521 mid.p521.PrivateKey := by
  constructor <;> first | exact default | exact ⟨default⟩

opaque high.agreement.x25519_from_pkcs8
  : high.agreement.Algorithm → Slice Std.U8 →
    Result (core.result.Result (mid.x25519.PrivateKey × high.agreement.PublicKey) error.Error)

opaque high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.encode_pkcs8
  : mid.x25519.PrivateKey → Slice Std.U8 → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

opaque high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.encode_scalar
  : mid.x25519.PrivateKey → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

noncomputable def curve25519_dalek.montgomery.MontgomeryPoint.mul_clamped :=
  Curve25519Dalek.montgomery.MontgomeryPoint.mul_clamped

noncomputable def curve25519_dalek.montgomery.MontgomeryPoint.mul_base_clamped :=
  Curve25519Dalek.montgomery.MontgomeryPoint.mul_base_clamped

end rind.portable
