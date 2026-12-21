module
public import Rind.X86_64.Kraken.State

@[expose] public section
namespace Rind.X86_64.Ground

abbrev MemOp := VG.X86_64.MemOp

def address (m : MemOp) (scale : Width) : AddrExpr :=
  ⟨some (.reg (reg m.base)), m.index.map fun i => ⟨reg i, scale⟩, .int64 (.ofInt m.disp)⟩

theorem Related.ea [Kraken.Labels] {s : Cpu} {k : MachineData} (h : Related s k)
    (m : MemOp) (scale : Width) (hs : scale.bytes = m.scale) (p : Std.Rco Int64) :
    AddrExpr.interp (address_size := ⟨.W64⟩) (address m scale) k.regs p = s.ea m := by
  have disp : BitVec.ofInt 64 (Int64.ofInt m.disp).toInt = BitVec.ofInt 64 m.disp :=
    BitVec.ofInt_toInt (x := BitVec.ofInt 64 m.disp)
  cases hi : m.index <;>
    simp [address, AddrExpr.interp, ConstExpr.interp!, hi, h.gpr, BitVec.toAddressSize,
      BitVec.signed, BitVec.take, VG.X86_64.State.ea, BitVec.ofInt_add, BitVec.ofInt_mul, hs,
      Width.bits] <;> simpa using disp

theorem lea (d : Gpr) (m : MemOp) (scale : Width) (hs : scale.bytes = m.scale) :
    RindRefines (.lea d m) (.regular .W64 .W64 (.lea (g d) (address m scale))) := by
  intro s t k h e
  simp only [exec] at e
  split at e <;> cases e
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, Operation.interp, h.ea m scale hs p, true_and]
  exact ⟨rfl, rfl, h.write d _⟩

def prefetch (a : AddrExpr) : _root_.Instr := .regular .W64 .W64 (.prefetch .t0 a)

theorem prefetcht0 (m : MemOp) (scale : Width) :
    RindRefines (.prefetcht0 m) (prefetch (address m scale)) := by
  intro s t k h e
  change some s = some t at e
  obtain rfl := Option.some.inj e
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro _ p
  exact ⟨rfl, rfl, rfl, h⟩

/-- Prefetch addresses can be recovered from the AST before interpretation. -/
theorem prefetch_address [Kraken.Labels] {s : State} {k : MachineData} (h : Related s.vg k)
    (m : MemOp) (scale : Width) (hs : scale.bytes = m.scale) (p : Std.Rco Int64) :
    addrs (.prefetcht0 m) s =
      [AddrExpr.interp (address_size := ⟨.W64⟩) (address m scale) k.regs p] := by
  rw [h.ea m scale hs p]
  rfl

/-- The two lookahead hints in AES-GCM have identical Kraken effects even
though their leakage traces differ. This holds before applying Effects.All. -/
theorem prefetch_effects [Kraken.Labels] (s : State) (k : MachineData)
    (p : Std.Rco Int64) (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    let a : MemOp := { base := .rdi, disp := 512 }
    let b : MemOp := { base := .rdi, disp := 576 }
    (prefetch (address a .W8)).interp k p next jmp =
      (prefetch (address b .W8)).interp k p next jmp ∧
    addrs (.prefetcht0 a) s ≠ addrs (.prefetcht0 b) s := by
  refine ⟨rfl, ?_⟩
  simp [addrs, VG.X86_64.State.ea]

end Rind.X86_64.Ground
