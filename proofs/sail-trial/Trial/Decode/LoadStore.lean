module
public import Trial.Decode.Rules
@[expose] public section

namespace Trial
open Armv9
variable [Hooks]

theorem loadStore (h : w &&& 0x0a000000#32 = 0x08000000) : Decodes w (Functions.__DecodeA64_LoadStore pc w) (ArmPilot.dispatch w) := by
  enter; unfold Functions.__DecodeA64_LoadStore; walk

end Trial
