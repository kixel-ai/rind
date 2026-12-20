module
public import Rind.Portable.Funs
public import Rind.Portable.SlhDsa.Types
@[expose] public section
open Aeneas Aeneas.Std Result rind.portable.slhdsa
set_option linter.dupNamespace false

namespace rind.portable

/-- Only drops call the wipe. No API theorem observes it. -/
opaque slhdsa.low.generic.zeroise.zeroise_value {T : Type} (inst : slhdsa.low.generic.zeroise.Zeroable T) :
  T → Result T

end rind.portable
