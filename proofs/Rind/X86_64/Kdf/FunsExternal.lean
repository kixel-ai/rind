module
public import Rind.Core.Fmt
public import Rind.X86_64.Kdf.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The functions the x86_64 HKDF and PBKDF2 translation leaves opaque, beside
the HMAC API's, which `Rind.X86_64.HmacDispatch` models: each as the Rust
standard library or rind defines it. -/

namespace rind.x86_64.kdf

/-- `Digest`'s derived `Clone`, which copies its algorithm and bytes. -/
def high.digest.Digest.Insts.CoreCloneClone.clone (d : high.digest.Digest) :
    Result high.digest.Digest :=
  ok d

-- COPY-BEGIN not-portable: requires the target's HPKE translation, which needs its AEAD model
/-- Wiping a value, which no proof observes: the translation ignores drops.
HPKE's `Exporter` drops through it, under this translation's own copy of the
`Zeroable` trait. -/
opaque low.generic.zeroise.zeroise_value {T : Type} (ZeroableInst : low.generic.zeroise.Zeroable T) :
  T → Result T
-- COPY-END not-portable

/-- `ZeroableRef::get`, which panics only on a wiped value, and only a drop
wipes one: its value. -/
def low.generic.zeroise.ZeroableRef.get {T : Type} (x : T) : Result T := ok x

/-! The header and AEAD models, lifted into what this translation calls them
in. Each lift is what the Rust does: `key_len` is pure.
Refusing a key is `fail .panic`, which is what `expect` does when the KeyType
impls call them, so each KeyType impl panics exactly where it does. -/

/-- `quic::Algorithm::key_len`. -/
def aead.quic.Algorithm.key_len (self : aead.quic.Algorithm) : Result Usize :=
  ok (rind.x86_64.symmetric.aead.quic.Algorithm.key_len self)

/-- `HeaderProtectionKey::new`, refusing as `expect` panics. -/
def aead.quic.HeaderProtectionKey.new (algorithm : aead.quic.Algorithm) (key : Slice Std.U8) :
    Result (core.result.Result aead.quic.HeaderProtectionKey error.Error) := do
  let r ← rind.x86_64.symmetric.aead.quic.HeaderProtectionKey.new algorithm key
  match r with
  | .Ok k => ok (.Ok k)
  | .Err _ => fail .panic

-- COPY-BEGIN not-portable: requires the target's AEAD model
def aead.Tag.Insts.CoreConvertAsRefSliceU8.as_ref (tag : aead.Tag) : Result (Slice U8) :=
  ok tag.bytes.to_slice

def aead.Key.seal_in_place_separate_tag (key : aead.Key) (nonce : aead.Nonce)
    (aad buf : Slice U8) : Result (core.result.Result aead.Tag error.Error × Slice U8) :=
  rind.x86_64.symmetric.aead.Key.seal_in_place_separate_tag key ⟨nonce⟩ aad buf

def aead.Key.open_in_place_separate_tag (key : aead.Key) (nonce : aead.Nonce)
    (aad : Slice U8) (tag : aead.Tag) (buf : Slice U8) :
    Result (core.result.Result (Slice U8) error.Error ×
      (core.result.Result (Slice U8) error.Error → Slice U8)) := do
  let (r, out) ← rind.x86_64.symmetric.aead.Key.open_in_place_separate_tag key ⟨nonce⟩ aad tag buf
  ok (r, fun returned => buf.setSlice! 0 (match r, returned with
    | .Ok _, .Ok body => body.val
    | _, _ => out.val))

/-- The returned mutable borrow covers the plaintext prefix. On failure the
caller sees the AEAD's output, including any erasure, with the tag untouched. -/
def aead.Key.open_in_place (key : aead.Key) (nonce : aead.Nonce) (aad buf : Slice U8) :
    Result (core.result.Result (Slice U8) error.Error ×
      (core.result.Result (Slice U8) error.Error → Slice U8)) := do
  let (r, out) ← rind.x86_64.symmetric.aead.Key.open_in_place key ⟨nonce⟩ aad buf
  ok (r, fun returned => buf.setSlice! 0 (match r, returned with
    | .Ok _, .Ok body => body.val
    | _, _ => out.val))

/-- `Algorithm::key_len`. -/
def aead.Algorithm.key_len (self : aead.Algorithm) : Result Usize :=
  ok (rind.x86_64.symmetric.aead.Algorithm.key_len self)

/-- `Key::new`, refusing as `expect` panics. -/
def aead.Key.new (algorithm : aead.Algorithm) (key : Slice Std.U8) :
    Result (core.result.Result aead.Key error.Error) := do
  let r ← rind.x86_64.symmetric.aead.Key.new algorithm key
  match r with
  | .Ok k => ok (.Ok k)
  | .Err _ => fail .panic
-- COPY-END not-portable

end rind.x86_64.kdf
