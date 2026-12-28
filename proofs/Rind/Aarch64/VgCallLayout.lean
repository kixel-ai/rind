module
public import Cosim.VgLayout
public import Rind.Aarch64.SailMachineLayout
public import Rind.CallDesc
@[expose] public section

/-!
# VG's aarch64 functions on Arm's Sail machine

What it means that a machine is loaded with a VG program and the functions it
calls, and which static tables they read. `Emission.listing` gives each
function's words and relocations. No calling rule names any of this:
`Rind.Aarch64.VgRelease` proves it from the release build's words, which they do.
-/

namespace ArmPilot.Routine
open VG VG.AArch64 rind.abi

/-- A VG function as the release build emits it: hot words, RET, then the arms laid out after it. -/
def vgObject (c : Prog isa) : Object :=
  ⟨(Linked.Emission.listing c).map fun l => (l.words.toList, l.relocs)⟩

/-- `c` at `p`, and each function it calls, directly or through another, at its symbol. -/
structure LoadedVg (im : Image) (c : Prog isa) (p : Addr) : Prop extends LinkedCode im (vgObject c) p where
  callee : ∀ x ∈ c.calls, LinkedCode im (vgObject x.2) (im.symbols x.1)

def Machine.gpr (a : Machine) (r : Reg) : Addr := a.x r.index

/-- The tables that the instructions of `c`, and of the functions it calls, name. -/
def vgTables (c : Prog isa) : List (String × List (BitVec 64)) :=
  printer.codeTables c ++ c.calls.flatMap fun x => printer.codeTables x.2

/-- One table, as the immutable `static` of 64-byte alignment that the emitter declares. -/
def vgStatic (ws : List (BitVec 64)) : Arg := .ref (ws.flatMap BitVec.toLEBytes) 64

end ArmPilot.Routine

/-- The general registers an AAPCS64 function may change. -/
def rind.aarch64.model.volatile : List VG.AArch64.Reg := [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10,
  .x11, .x12, .x13, .x14, .x15, .x16, .x17]
