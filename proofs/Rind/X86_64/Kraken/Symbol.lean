module
public import Rind.X86_64.Kraken.Path

@[expose] public section
namespace Rind.X86_64.Ground

/-- The displacement in the linked text, measured from the end of the
instruction. Object-file placeholders are not runtime addresses. -/
def Linked (p : Std.Rco Int64) (disp : BitVec 32) (v : VG.Addr) : Prop :=
  p.upper.toBitVec + disp.signExtend 64 = v

variable [Kraken.Labels] {p : Std.Rco Int64} {base : DataMem} {s t : State}
    {disp : BitVec 32} {d : Gpr}

def rip (disp : BitVec 32) : AddrExpr := relative (.ofBitVec (disp.signExtend 64))

theorem Edge.leaSym {m : SymOp} (e : exec (.leaSym d m) s = some t)
    (link : Linked p disp ((Mem.sym m).ea s.vg)) :
    Edge base p (.regular .W64 .W64 (.lea (g d) (rip disp))) s [] t p.upper := by
  simp only [exec] at e
  split at e <;> cases e
  exact .symbol s _ link

theorem Edge.vgSym {name} (e : exec (.vg (.leaSym d name)) s = some t)
    (link : Linked p disp (s.vg.syms name)) :
    Edge base p (.regular .W64 .W64 (.lea (g d) (rip disp))) s [] t p.upper := by
  simp only [exec, VG.X86_64.exec, Option.map_some, Option.some.injEq] at e
  subst t
  exact .symbol s _ link

theorem Edge.movSym {m : SymOp} (e : exec (.movSym d m) s = some t)
    (link : Linked p disp ((Mem.sym m).ea s.vg)) :
    Edge base p (.regular .W64 .W64 (.mov (.reg (g d)) (.mem (rip disp)))) s
      [.addr ((Mem.sym m).ea s.vg)] t p.upper := by
  simp only [exec, VG.X86_64.State.load64] at e
  split at e <;> try contradiction
  split at e <;> cases e
  rename_i rd
  apply Edge.access (.symbol d _)
  intro k _ h
  have b := h.regions _ _ rd
  unfold Linked at link
  simp only [run, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, relative_eq,
    Int64.toBitVec_ofBitVec, link, MachineData.load, MachineData.set, Width.bytes,
    BitVec.zeroExtend, BitVec.setWidth_eq, h.bytes.load b, readBits]
  apply transfer (.inl rfl) b.bound
  exact ⟨rfl, rfl, fun _ => id, h.write d _, h.bytes, h.regions⟩

omit [Kraken.Labels] in
/-- VG exposes the offset for table operands. Equal public symbol
addresses turn equal offsets into equal physical reads. -/
theorem table_address {s u : Cpu} (m : MemOp) (name : String)
    (first : s.gpr m.base = s.syms name) (second : u.gpr m.base = u.syms name)
    (publicBase : s.syms name = u.syms name)
    (same : s.ea m - s.gpr m.base = u.ea m - u.gpr m.base) :
    s.ea m = u.ea m := by
  rw [first, second, publicBase] at same
  simpa using congrArg (· + u.syms name) same

end Rind.X86_64.Ground
