module
public import Rind.Core.Fmt
public import Rind.X86_64.Kdf.Types
public import Rind.X86_64.Symmetric.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The functions the x86_64 HKDF and PBKDF2 translation leaves opaque, beside
the HMAC API's, which `Rind.X86_64.HmacDispatch` models: each as the Rust
standard library or rind defines it. -/

namespace rind.x86_64.kdf

/-- `RawDigest`'s derived `Clone`, which copies its algorithm and bytes. -/
def high.digest.RawDigest.Insts.CoreCloneClone.clone (d : high.digest.RawDigest) :
    Result high.digest.RawDigest :=
  ok d

/-- `ZeroableRef::get`, which panics only on a wiped value, and only a drop
wipes one: its value. -/
def low.generic.zeroise.ZeroableRef.get {T : Type} (x : T) : Result T := ok x

end rind.x86_64.kdf
