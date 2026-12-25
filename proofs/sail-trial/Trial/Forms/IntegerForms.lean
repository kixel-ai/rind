module
public import Trial.Forms.Integer
public import Trial.Form
@[expose] public section

namespace Trial
open Armv9
variable [Hooks] [El0]
set_option maxHeartbeats 1000000

/-- Integer instructions without a loop. -/
def isInteger : ArmPilot.Fields → Bool
  | .add .. | .addsImm .. | .subImm .. | .subsImm .. | .addReg .. | .adds .. | .sub .. | .subs .. | .adc .. | .adcs ..
  | .sbc .. | .sbcs .. | .addFromSp .. | .subFromSp .. | .andR .. | .andsR .. | .bicR .. | .eorR .. | .ornR ..
  | .orrR .. | .lslv .. | .lsrv .. | .ccmpReg .. | .ccmp .. | .csel .. | .csinc .. | .csinv .. | .csneg ..
  | .extr .. | .madd .. | .movk .. | .movn .. | .movz .. | .umaddl .. | .umulh .. | .adr .. | .adrp .. => true
  | _ => false

theorem integer : ∀ f, isInteger f → Form f := by forms

/-- NOP is one of the 32 hints Sail decodes together. -/
def isHint : ArmPilot.Fields → Bool
  | .nop .. => true
  | _ => false

theorem hint : ∀ f, isHint f → Form f := by
  intro f c; cases f <;> first
    | exact absurd c Bool.false_ne_true
    | (refine Form.of rfl fun fixed _ => ?_
       obtain ⟨rfl, rfl⟩ := fixed
       exact Refines.skip pick fun _ _ => .pure rfl)

end Trial
