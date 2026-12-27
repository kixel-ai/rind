module
public import Rind.X86_64.ChaCha20.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
The types the x86_64 AEAD and header-protection translation that leaves AES
opaque, `Rind.X86_64.ChaChaApi.Funs`, does not define: AES's own, which
ChaCha20's theorems say nothing of, and the two dispatch types
`Rind.X86_64.Symmetric.TypesExternal` models alike. `admin/prove` writes the
aarch64 copy.
-/

namespace rind.x86_64.chachaapi

opaque mid.aes.Aes : Type
opaque mid.aes_gcm.AesGcm : Type
opaque mid.gcm_sealer.State : Type

/-- A header-protection key with its cipher's mask, as `Rind.X86_64.QuicDispatch` models it:
the key, since `Masker::new` builds every one with `C`'s own `mask`, which the
model calls directly. -/
@[reducible] def aead.quic.Masker (C : Type) : Type := C

/-- An expanded AEAD key with its cipher's functions, as `Rind.X86_64.AeadDispatch`
models it: the key, since `Expanded::expand` builds every one with `C`'s own
`seal` and `open`, which the model calls directly. -/
@[reducible] def aead.Expanded (C : Type) : Type := C

end rind.x86_64.chachaapi
