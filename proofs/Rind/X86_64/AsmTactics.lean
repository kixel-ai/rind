module
public import Rind.Asm.Tactics
public import RindIsa.X86_64
@[expose] public section

/-! `step_block` on rind's x86_64 model. Operand addresses stay as `State.ea`, for a
block whose hypotheses say what they are; add `VG.X86_64.State.ea` to compute them. -/

macro_rules
  | `(tactic| asm_exec [$xs,*]) => `(tactic|
    simp [$xs,*, VG.execBlock, Rind.X86_64.isa, Rind.X86_64.exec, Rind.X86_64.addrs,
      Rind.X86_64.moveSp, Rind.X86_64.claimed, VG.X86_64.exec, VG.X86_64.addrs,
      VG.X86_64.execAlu, VG.X86_64.readSrc, VG.X86_64.srcAddrs, VG.X86_64.execCmov,
      VG.X86_64.eval, VG.X86_64.arithFlags, VG.X86_64.VOp.exec, VG.X86_64.State.setReg,
      VG.X86_64.State.setV, VG.X86_64.State.setFlags, VG.X86_64.State.load64,
      VG.X86_64.State.store64, VG.X86_64.State.store128, VG.X86_64.State.store256] <;> rfl)
