module
public import Rind.Aarch64.Aes.Types
public import Rind.Aarch64.ChaCha20.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.aarch64.symmetric

/-- A header-protection key with its cipher's mask, as `Rind.Aarch64.QuicDispatch` models it:
the key, since `Masker::new` builds every one with `C`'s own `mask`, which the
model calls directly. -/
@[reducible] def aead.quic.Masker (C : Type) : Type := C

/-- An expanded AEAD key with its cipher's functions, as `Rind.Aarch64.AeadDispatch`
models it: the key, since `Expanded::expand` builds every one with `C`'s own
`seal` and `open`, which the model calls directly. -/
@[reducible] def aead.Expanded (C : Type) : Type := C

end rind.aarch64.symmetric
