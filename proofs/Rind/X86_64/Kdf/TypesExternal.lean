module
public import Rind.X86_64.HmacDispatch
public import Rind.X86_64.QuicDispatch
-- COPY-BEGIN not-portable
public import Rind.X86_64.AeadDispatch
-- COPY-END not-portable
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The types the x86_64 HKDF and PBKDF2 translation, `Rind.X86_64.Kdf.Funs`,
leaves opaque: the HMAC and digest APIs' and the entry
guard, which it reaches as `Rind.X86_64.HmacDispatch` and the translation below
define them, in the namespace above its own. -/

namespace rind.x86_64.kdf

abbrev aead.quic.Algorithm := rind.x86_64.symmetric.aead.quic.Algorithm
abbrev aead.quic.HeaderProtectionKey := rind.x86_64.symmetric.aead.quic.HeaderProtectionKey
-- COPY-BEGIN not-portable: its KDF pass translates no `aead::Key`
abbrev aead.Algorithm := rind.x86_64.symmetric.aead.Algorithm
abbrev aead.Key := rind.x86_64.symmetric.aead.Key
abbrev aead.Tag := rind.x86_64.symmetric.aead.Tag
-- COPY-END not-portable

end rind.x86_64.kdf
