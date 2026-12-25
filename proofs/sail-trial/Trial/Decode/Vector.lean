module
public import Trial.Decode.Rules
@[expose] public section

namespace Trial
open Armv9
variable [Hooks]

theorem dataProcFPSIMD (h : w &&& 0x0e000000#32 = 0x0e000000) : Decodes w (Functions.__DecodeA64_DataProcFPSIMD pc w) (ArmPilot.dispatch w) := by
  enter; unfold Functions.__DecodeA64_DataProcFPSIMD; walk

end Trial
