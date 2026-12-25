module
public import Trial.Values
@[expose] public section

/-! A state of Sail's for each of the slice's: `Trial/Model.lean` proves them related, and the random
comparisons start from it. -/

namespace Trial
open Armv9 Register

def allRegisters : List Register := (List.range 147).map Register.ofNat
instance : (r : Register) → Inhabited (RegisterType r) := fun r => by cases r <;> exact inferInstance

/-- x0-x30 as `x` has them, the first `n` of them. -/
def withX (x : Nat → BitVec 64) (v : Values) : Nat → Values
  | 0 => v
  | n + 1 => upd (withX x v n) (gpr n) (cast (gprType n).symm (x n))

/-- A CPU with every feature. No EL2 is in use, EL1 runs in AArch64, and it and EL3 let EL0 use FP and
SVE, at this vector length. Everything else is 0. -/
def settingsOf (l : ArmPilot.VL) : Values
  | .FeatureImpl => .replicate 259 true
  | .CPACR_EL1 => .allOnes 64
  | .SCR_EL3 => 0x400#64
  | .CPTR_EL3 => 0x100#64
  | .ZCR_EL1 | .ZCR_EL3 => .ofNat 64 (l.bits / 128 - 1)
  | .__max_implemented_smeveclen => (2048 : Int)
  | _ => default
/-- The registers for the machine `m`. -/
def valuesButX (m : ArmPilot.Machine) : Values
  | .PSTATE => { (default : ProcState) with
    N := m.nzcv.extractLsb' 3 1, Z := m.nzcv.extractLsb' 2 1, C := m.nzcv.extractLsb' 1 1, V := m.nzcv.extractLsb' 0 1
    DIT := .ofBool m.dit, EL := 0b00#2, nRW := 0#1, SM := 0#1 }
  | .SP_EL0 => m.sp
  | ._PC => m.pc
  | .__BranchTaken => false
  | ._Z => (Vector.ofFn fun i : Fin 32 => m.z i : Vector (BitVec 2048) 32)
  | r => settingsOf m.vl r
def valuesOf (m : ArmPilot.Machine) : Values := withX m.x (valuesButX m) 31

/-- Registers with these values. -/
def load (v : Values) : List Register → Std.ExtDHashMap Register RegisterType
  | [] => ∅
  | r :: rs => (load v rs).insert r (v r)

end Trial
