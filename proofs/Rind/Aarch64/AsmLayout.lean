module
public import RindIsa.AArch64
@[expose] public section

open VG VG.AArch64
namespace rind.aarch64.asm

abbrev S := Rind.AArch64.State
abbrev I := Rind.AArch64.isa

/-- What VG's part of the state keeps that no instruction of these
routines changes but through a frame: the stack pointer, DIT, the regions,
and what the model does not know. -/
def others (g : VG.AArch64.State) := (g.dit, g.rd, g.wr, g.unknowns, g.syms)

end rind.aarch64.asm
