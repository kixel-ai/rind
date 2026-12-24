module
public import Rind.Armv7.Aes.Types
public import Rind.Armv7.ChaCha20.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.armv7.symmetric

/-- An expanded AEAD key with its cipher's functions, as `Rind.Armv7.AeadDispatch`
models it: the key, since `Expanded::expand` builds every one with `C`'s own
`seal` and `open`, which the model calls directly. -/
@[reducible] def aead.Expanded (C : Type) : Type := C

/-- A header-protection key with its cipher's mask, as `Rind.Armv7.QuicDispatch` models it:
the key, since `Masker::new` builds every one with `C`'s own `mask`, which the
model calls directly. -/
@[reducible] def aead.quic.Masker (C : Type) : Type := C

end rind.armv7.symmetric
