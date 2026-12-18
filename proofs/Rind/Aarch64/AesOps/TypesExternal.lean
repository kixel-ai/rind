module
public import Rind.Aarch64.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.aarch64

opaque low.aarch64.aes_gcm_vg.VgKey : Type

structure low.aarch64.aes_gcm_vg.LazyVgKey where
  ctx : Option low.aarch64.aes_gcm_vg.VgKey
  token : low.aarch64.cpu.HaveCryptoExt

end rind.aarch64
