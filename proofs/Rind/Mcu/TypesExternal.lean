module
public import Aeneas
public import Rind.Core
public import Rind.Der.Funs
public import Rind.Mcu.DigestAlgorithm
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The rind types the translation for 32-bit microcontrollers leaves opaque.
`Rind.Mcu.QuicDispatch` and `Rind.Mcu.DigestDispatch` model `Masker` and
`Ops`, and `Rind.Mcu.DigestAlgorithm` `Algorithm` and `Digest`. -/

namespace rind.mcu

/-- The entry guard every operation holds, which changes no value and which no
model reads. -/
structure low.entry.Entry where

/-- An AES key, whose header protection no proof covers. -/
opaque mid.aes.Aes : Type

/-- A SHA-3 context, whose sponge no proof covers. -/
opaque mid.sha3.Sha3Context (R : Std.Usize) (OUT : Std.Usize) : Type

/-- The AEAD dispatch holds each expanded key with its cipher's own operations. -/
@[reducible] def aead.Expanded (C : Type) : Type := C

/-- AES-GCM keys are outside this translation. -/
opaque mid.aes_gcm.AesGcm : Type

/-- A header-protection key with its cipher's mask, as
`Rind.Mcu.QuicDispatch` models it: the key, since `Masker::new` builds
every one with `C`'s own `mask`, which the model calls directly. -/
@[reducible] def aead.quic.Masker (C : Type) : Type := C

/-- A hash's context functions, as `Rind.Mcu.DigestDispatch` models them:
nothing, since `Hashing::start` builds the only one, of `C`'s own
`HashContext` functions, which the model calls directly. -/
@[reducible] def high.digest.Ops (_C : Type) : Type := Unit

end rind.mcu
