module
public import RindIsa.X86_64
@[expose] public section

open VG VG.X86_64
namespace rind.x86_64.asm

abbrev S := Rind.X86_64.State
abbrev I := Rind.X86_64.isa

/-- What VG's state keeps that no instruction here but `ldmxcsr` changes. -/
def others (g : VG.X86_64.State) :=
  (g.ymmHi, g.zmmHi, g.ymmH, g.zmmHiH, g.mxcsr, g.rd, g.unknowns, g.syms)

end rind.x86_64.asm
