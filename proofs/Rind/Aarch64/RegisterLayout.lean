module
public import RindIsa.AArch64
@[expose] public section

/-! A register-only frame preserves flags and memory too. -/

open VG VG.AArch64
namespace rind.aarch64.registers

/-- What no instruction of a block changes, of VG's part of the state. -/
def others (g : VG.AArch64.State) :=
  (g.sp, g.c, g.nf, g.zf, g.vf, g.dit, g.mem, g.rd, g.wr, g.unknowns, g.syms)

/-- `s'` is `s` but for the vector registers `vs` and general ones `gs`. -/
structure Frame (s s' : Rind.AArch64.State) (vs : List VReg) (gs : List Reg) : Prop where
  v : ∀ r, r ∉ vs → s'.vg.v r = s.vg.v r
  gpr : ∀ r, r ∉ gs → s'.vg.gpr r = s.vg.gpr r
  others : others s'.vg = others s.vg
  x29 : s'.x29 = s.x29

end rind.aarch64.registers
