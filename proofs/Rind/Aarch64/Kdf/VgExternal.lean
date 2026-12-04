module
public import Rind.Aarch64.Kdf.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The aarch64 KDF translation models the wipe of `Key::verify`'s derived
key using its own `Zeroable`. `admin/prove` imports this module into
`Rind.Aarch64.Kdf.FunsExternal`. -/

namespace rind.aarch64.kdf

/-- `low::zeroise` replaces each element with its all-zero value. -/
def low.generic.zeroise.zeroise {T : Type} (inst : low.generic.zeroise.Zeroable T)
    (s : Slice T) : Result (Slice T) :=
  ok (Slice.from (List.replicate s.length inst.zero) (by simpa using s.property))

end rind.aarch64.kdf
