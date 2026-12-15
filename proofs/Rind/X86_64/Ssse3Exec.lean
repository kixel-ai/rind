module
public import RindIsa.X86_64
public import VerifiedGarbage.Proof.Framework.Block
@[expose] public section

/-! Shared instruction steps for the SSSE3 GHASH and vpaes kernels. -/

namespace Rind.X86_64.Ssse3
open VG VG.X86_64

/-- The two obligations of MOVDQA, including the value at the address. -/
def ReadRow (s : State) (a : Addr) (v : BitVec 128) : Prop :=
  a.toNat % 16 = 0 ∧ s.vg.load128 a = some v

theorem load {s : State} {d : XReg} {a : MemOp} {v : BitVec 128}
    (h : ReadRow s (s.vg.ea a) v) :
    isa.exec (.movdqaLoad d a) s = some { s with vg := s.vg.setXmm d v } := by
  simp only [isa, Rind.X86_64.exec, h.1, ite_true, h.2, Option.map_some]

theorem run_vector {op : XOp} {is : List Instr} {s : State} :
    runBlock isa (.vg (.xop op) :: is : List Instr) s = runBlock isa is { s with vg := op.exec s.vg } := by
  rw [runBlock]
  rfl

theorem run_nil {s : State} : runBlock isa ([] : List Instr) s = some s := by rw [runBlock]

theorem xmm_set (g : VG.X86_64.State) (d r : XReg) (v : BitVec 128) :
    (g.setXmm d v).xmm r = if r = d then v else g.xmm r := rfl

end Rind.X86_64.Ssse3
