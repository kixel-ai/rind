module
public import Trial.Slice
public import Trial.Auto
public import Trial.Access
public import Trial.Decode.All
@[expose] public section

/-! What is proven of each form, and the tactics that prove it for a list of forms. -/

namespace Trial
open Armv9

/-- The slice's step after decoding. A branch below 2^55 goes where it says. -/
def stepRun (f : ArmPilot.Fields) : ArmPilot.SailM Unit := do ArmPilot.run f; if branches f then lowPc else next

/-- The bytes of each access a load or store makes, and whether it stores. A pair makes two. Other
forms make none. -/
def accesses : ArmPilot.Fields → Nat × Bool
  | .ldrPost _ _ _ _ size | .ldrPre _ _ _ _ size | .ldr _ _ _ _ size | .ldrbPost _ _ _ _ size | .ldrbPre _ _ _ _ size
  | .ldrb _ _ _ _ size | .ldrReg _ _ _ _ _ _ size | .ldrbReg _ _ _ _ _ _ size | .ldur _ _ _ _ size
  | .ld1 _ _ size .. | .ld1Post _ _ size .. | .ld2Post _ _ size .. | .ld4r _ _ size .. | .ld4rPost _ _ size .. => (1 <<< size.toNat, false)
  | .strPost _ _ _ _ size | .strPre _ _ _ _ size | .str _ _ _ _ size | .strbPost _ _ _ _ size | .strb _ _ _ _ size
  | .strReg _ _ _ _ _ _ size | .stur _ _ _ _ size | .st1 _ _ size .. | .st1Post _ _ size .. => (1 <<< size.toNat, true)
  | .ldrVPost _ _ _ opc size | .ldrV _ _ _ opc size => (1 <<< (opc.extractLsb' 1 1 ++ size).toNat, false)
  | .strVPost _ _ _ opc size | .strV _ _ _ opc size | .strQReg _ _ _ _ _ opc size => (1 <<< (opc.extractLsb' 1 1 ++ size).toNat, true)
  | .ld1S .. => (4, false)
  | .st1S .. => (4, true)
  | .ldpVPost _ _ _ _ _ opc | .ldpV _ _ _ _ _ opc => (4 <<< opc.toNat, false)
  | .stpVPost _ _ _ _ _ opc | .stpVPre _ _ _ _ _ opc | .stpV _ _ _ _ _ opc => (4 <<< opc.toNat, true)
  | .ldpPost _ _ _ _ _ opc | .ldp _ _ _ _ _ opc => (4 <<< (opc.extractLsb' 1 1).toNat, false)
  | .stpPost _ _ _ _ _ opc | .stpPre _ _ _ _ _ opc | .stp _ _ _ _ _ opc => (4 <<< (opc.extractLsb' 1 1).toNat, true)
  | _ => (0, false)

/-- Look a form up in `accesses`. -/
scoped macro "table" : tactic => `(tactic| with_unfolding_all rfl)

section
variable [Hooks] [El0]

/-- Sail's step after decoding does what the slice's does, if it loads and stores where EL0 may. -/
def Form (f : ArmPilot.Fields) : Prop := Fixed f → (∀ g, needs f = some g → Cpu.has g) → ∀ k [Later k],
  Refines Eq (sailRun f >>= fun _ => finish) (stepRun f >>= checked k (accesses f).1 (accesses f).2)

theorem unneeded (_ : ∀ g, needs f = some g → Cpu.has g) (_ : needs f = none) : True := trivial
/-- For all but branches, the instruction alone is enough. -/
theorem Form.of (b : branches f = false) (h : Fixed f → (∀ g, needs f = some g → Cpu.has g) → Refines Eq (sailRun f) (ArmPilot.run f)) : Form f := by
  intro fixed has _ _
  simp only [stepRun, b, Bool.false_eq_true, ite_false]
  exact ((h fixed has).bind fun _ _ _ => nextInstruction).last
instance : Keeps next where keeps h := by cases h; exact List.prefix_refl _
/-- A load or store. -/
theorem Form.memory (b : branches f = false) (h : Fixed f → ∀ k [Later k], Refines Eq (sailRun f) (ArmPilot.run f >>= checked k (accesses f).1 (accesses f).2)) : Form f := by
  intro fixed _ k _
  simp only [stepRun, b, Bool.false_eq_true, ite_false, bind_assoc]
  exact (h fixed k).within fun _ _ _ => nextInstruction.last

abbrev BranchRefines (p : Armv9.SailM Unit) (q : ArmPilot.SailM Unit) : Prop :=
  Refines Eq (p >>= fun _ => finish) (q >>= fun _ => lowPc)
theorem Form.branch (b : branches f = true) (h : Fixed f → (∀ g, needs f = some g → Cpu.has g) → BranchRefines (sailRun f) (ArmPilot.run f)) : Form f := by
  intro fixed has _ _
  simp only [stepRun, b, ite_true]
  exact (h fixed has).last
end

/-- Unfold a form's two decoders, at the opcode bits it fixes. -/
scoped macro "decoders" : tactic => `(tactic| (intro fixed has; (first | replace has := has _ rfl | replace has := unneeded has rfl | skip); heads; dsimp only; heads; (try simp only [Fixed] at fixed); (try simp only [fixed])))
/-- All forms `c` lists: each by walking its two decoders. -/
scoped macro "forms" : tactic => `(tactic| (intro f c; cases f <;> first
  | exact absurd c Bool.false_ne_true
  | (refine Form.of rfl ?_; decoders; go; done)
  | (refine Form.branch rfl ?_; decoders; unfold BranchRefines; go; done)))

end Trial
