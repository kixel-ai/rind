module
public import Trial.Decode.Integer
public import Trial.Decode.LoadStore
public import Trial.Decode.Vector
@[expose] public section

namespace Trial
open Armv9
variable [Hooks]

theorem decodes (w : BitVec 32) (pc : Int) : Decodes w (Functions.__DecodeA64 pc w) (ArmPilot.dispatch w) := by
  have unallocated (h : w &&& 0x1c000000 = 0 ∨ w &&& 0x1e000000 = 0x06000000) {p} : Decodes w p (ArmPilot.dispatch w) := by
    rw [show ArmPilot.dispatch w = .none by unfold ArmPilot.dispatch; nothing]
    exact .none
  unfold Functions.__DecodeA64
  simp only [Sail.BitVec.extractLsb]
  refine .branch (fun _ => unallocated (by bv_decide)) fun _ => .branch (fun _ => unallocated (by bv_decide)) fun _ =>
    .branch (fun _ => unallocated (by bv_decide)) fun _ => .branch (fun _ => sve (by bv_decide)) fun _ =>
    .branch (fun _ => unallocated (by bv_decide)) fun _ => .branch (fun _ => dataProcImm (by bv_decide)) fun _ =>
    .branch (fun _ => branchExcSys (by bv_decide)) fun _ => .branch (fun _ => loadStore (by bv_decide)) fun _ =>
    .branch (fun _ => dataProcReg (by bv_decide)) fun _ => dataProcFPSIMD (by bv_decide)

end Trial
