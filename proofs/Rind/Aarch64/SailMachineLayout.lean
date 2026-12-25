module
public import Rind.Abi
public import Rind.Aarch64.SailLayout

/-!
# Calls observed on Arm's Sail machine

`SailCall` reads a run through `RindRelated`, so its result fixes every
register. A contract proved on the machine itself may leave the scratch
registers open, so `MachineCall` observes the machine and names no RindIsa
state. No calling rule names one: `Sound.words` in `Aapcs64Proof.lean` turns the
rule over release words into it.
-/

@[expose] public section
namespace ArmPilot.Routine
open VG Rind.AArch64

/-- A machine and the image it fetches from. -/
structure Running where
  image : Image
  cpu : Machine

/-- From `c` loaded at the PC, the machine's own run returns to its link. The
entry layout supplies the loaded words. The model trace stays unused, as in
`SailRun`. -/
def MachineRun (c : Object) (s : Running) (_ : List Leak) (u : Running) : Prop :=
  LoadedCode s.image c s.cpu.pc ∧ (∃ pcs, s.image.OnSail s.cpu pcs u.cpu) ∧ u.cpu.pc = s.cpu.x 30

/-- As `SailCT`, for words whose proof reads the machine: `Pre` also reads the
image, and only the public parts agree. -/
def MachineCT (c : Object) (Pre : Running → Prop) (Pub : Machine → Machine → Prop) : Prop :=
  ∀ {im : Image} {a b : Machine}, LoadedCode im c a.pc → b.pc = a.pc → Pre ⟨im, a⟩ → Pre ⟨im, b⟩ → Pub a b →
    ∃ pcs data x y, im.OnSail a pcs x ∧ im.OnSail b pcs y ∧ x.pc = a.x 30 ∧ y.pc = b.x 30 ∧
      x.trace = a.trace ++ data ∧ y.trace = b.trace ++ data

/-- A call read from the machine's own Sail run. -/
abbrev MachineCall (α : Type) := rind.abi.Invocation Running (List Leak) α Object MachineRun

/-- AAPCS64's callee-saved state (§6.1.1, §6.1.2) and memory outside
`writable`. x18 belongs to the platform, and x30 is each routine's return
address, which both still hold on return. -/
structure Preserves (writable : Addr → Bool) (a b : Machine) : Prop where
  mem : ∀ p, writable p = false → b.mem p = a.mem p
  sp : b.sp = a.sp
  gpr : ∀ i, 18 ≤ i → i ≤ 30 → b.x i = a.x i
  vector : ∀ i, 8 ≤ i → i < 16 → (b.z i).setWidth 64 = (a.z i).setWidth 64
  dit : b.dit = a.dit

end ArmPilot.Routine
