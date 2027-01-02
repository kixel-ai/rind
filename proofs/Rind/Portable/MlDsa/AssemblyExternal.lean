module
public import Rind.Der.Exports
public import Rind.Portable.Funs
public import Rind.Portable.MlDsa.Types
@[expose] public section
open Aeneas Aeneas.Std Result

/-! Portable ML-DSA has no assembly calls. The family shares the DER decoders
with the other targets. Only drops use the wipes. -/

namespace rind.portable.mldsa

set_option linter.dupNamespace false in
opaque low.generic.zeroise.zeroise {T : Type _} (inst : low.generic.zeroise.Zeroable T) :
  Slice T → Result (Slice T)

opaque low.generic.zeroise.zeroise_value {T : Type} (inst : low.generic.zeroise.Zeroable T) :
  T → Result T

end rind.portable.mldsa
