module

public import VerifiedGarbage.TCB.AArch64.Isa

/-!
# Calls that keep the link in a register, on AArch64

A call (`bl`) overwrites the return address, `x30`. These keep it in a
register that the callee does not write, rather than in a frame: a general
register or the low half of a vector register.
-/

@[expose] public section

namespace VG.Impl.CallLink.AArch64

open VG.AArch64

/-- A call of `name`, with the link kept in `r`. -/
def viaReg (r : Reg) (name : String) (body : Prog isa) : Prog isa :=
  .seq (.block [.addImm .x r .x30 0]) (.seq (.call name body) (.block [.addImm .x .x30 r 0]))

/-- A call of `name`, with the link kept in `v`. -/
def viaVec (v : VReg) (name : String) (body : Prog isa) : Prog isa :=
  .seq (.block [.vop (.dup .d2 v .x30)]) (.seq (.call name body) (.block [.umov .x .x30 v 0]))

end VG.Impl.CallLink.AArch64
