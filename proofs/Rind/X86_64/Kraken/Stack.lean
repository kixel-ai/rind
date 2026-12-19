module
public import Rind.X86_64.Kraken.Path
import VerifiedGarbage.Proof.Framework.Mem

@[expose] public section
namespace Rind.X86_64.Ground

variable [Kraken.Labels] {p : Std.Rco Int64} {base : DataMem} {s t : State}

/-- A near call stores the address just past its own bytes. Instantiate
the model's unknown with exactly that public address. -/
theorem Edge.enter (off : Int64) (e : call s = some t)
    (ra : s.vg.unknowns 0 = p.upper.toBitVec)
    (down : (s.vg.gpr .rsp - 8).toNat ≤ (s.vg.gpr .rsp).toNat)
    (mapped : Regions t.vg base) :
    Edge base p (.regular .W64 .W64 (.call (.rel (.int64 off)))) s
      [.addr (s.vg.gpr .rsp - 8)] t (p.upper + off) ∧
    t.vg.mem.readW (t.vg.gpr .rsp) 64 = p.upper.toBitVec := by
  simp only [call, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
  obtain ⟨u, move, v, store, rfl⟩ := e
  simp only [moveSp, Option.bind_eq_some_iff] at move
  obtain ⟨n, _, move⟩ := move
  split at move
  · cases move
    unfold VG.X86_64.State.store64 at store
    split at store <;> cases store
    rename_i wr
    constructor
    · apply Edge.access (.call off)
      intro k ext h
      have regs := mapped.mono ext
      have b := regs.write wr
      change Backed k.dmem (s.vg.gpr .rsp - 8) 8 at b
      have sp : k.regs.get64 .rsp = s.vg.gpr .rsp := h.gpr .rsp
      simp only [run, Instr.interp, Operation.interp, RelRegOrMem.interp, ConstExpr.interp!,
        Int64.ofBitVec_toBitVec, sp, MachineData.store, Width.bytesv, Width.bytes]
      erw [h.bytes.load b]
      apply transfer (.inr rfl) b.bound
      have reg' := h.write .rsp (s.vg.gpr .rsp - 8)
      refine ⟨rfl, rfl, Extends.store _ _ _ _, { reg' with }, ?_,
        regs.mono (Extends.store _ _ _ _)⟩
      rw [← ra]
      exact h.bytes.store _ (n := 8) (by decide) _
    · exact (VG.Mem.readW_writeW_self64 _ _ _).trans ra
  · split at move
    · omega
    · contradiction

omit [Kraken.Labels] in
private theorem released {d} (h : Bytes s.vg.mem d) (keep : s.vg.unknowns 0 = 0)
    (up : (s.vg.gpr .rsp).toNat < (s.vg.gpr .rsp + 8).toNat) :
    Bytes (VG.X86_64.lose s.vg.mem (s.vg.gpr .rsp)
      ((s.vg.gpr .rsp + 8).toNat - (s.vg.gpr .rsp).toNat) s.vg.unknowns) d := by
  have size : (s.vg.gpr .rsp + 8).toNat - (s.vg.gpr .rsp).toNat = 8 := by
    simp [BitVec.toNat_add] at up ⊢
    omega
  intro x v hx
  rw [size]
  unfold VG.X86_64.lose
  dsimp only
  split
  · rename_i hi
    rw [Nat.div_eq_of_lt hi]
    simp [keep, h x v hx]
  · exact h x v hx

/-- Kraken does not overwrite a released frame. The model permits this
case by choosing a zero replacement mask for the released quadword. -/
theorem Edge.leave {entry : State} {ra : Int64}
    (saved : entry.vg.mem.readW (entry.vg.gpr .rsp) 64 = ra.toBitVec)
    (e : ret entry s = some t) (keep : s.vg.unknowns 0 = 0)
    (up : (s.vg.gpr .rsp).toNat < (s.vg.gpr .rsp + 8).toNat)
    (mapped : Regions t.vg base) (stack : Backed base (s.vg.gpr .rsp) 8) :
    Edge base p (.regular .W64 .W64 .ret) s [.addr (s.vg.gpr .rsp), .addr ra.toBitVec] t ra := by
  unfold ret at e
  split at e <;> try contradiction
  rename_i same
  have read := same.2.trans saved
  simp only [moveSp, Option.bind_eq_some_iff] at e
  obtain ⟨n, _, move⟩ := e
  split at move
  · omega
  split at move <;> cases move
  apply Edge.returns
  intro k ext h
  have b : Backed k.dmem (s.vg.gpr .rsp) 8 :=
    ⟨stack.bound, fun i hi => ext _ (stack.mapped i hi)⟩
  have sp : k.regs.get64 .rsp = s.vg.gpr .rsp := h.gpr .rsp
  simp only [run, Instr.interp, Operation.interp, sp, MachineData.load, Width.bytes,
    h.bytes.load b, readBits]
  apply transfer (.inl rfl) b.bound
  have reg' := h.write .rsp (s.vg.gpr .rsp + 8)
  refine ⟨?_, rfl, fun _ => id, { reg' with }, ?_, mapped.mono ext⟩
  · change Int64.ofBitVec (s.vg.mem.readW (s.vg.gpr .rsp) 64) = ra
    rw [read, Int64.ofBitVec_toBitVec]
  · exact released h.bytes keep up

theorem Edge.push (r : Gpr) (e : exec (.push r) s = some t)
    (down : (s.vg.gpr .rsp - 8).toNat ≤ (s.vg.gpr .rsp).toNat)
    (mapped : Regions t.vg base) :
    Edge base p (.regular .W64 .W64 (.push (.reg (g r)))) s
      [.addr (s.vg.gpr .rsp - 8)] t p.upper := by
  simp only [exec] at e
  split at e <;> try contradiction
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
  obtain ⟨u, move, v, store, rfl⟩ := e
  simp only [moveSp, Option.bind_eq_some_iff] at move
  obtain ⟨n, _, move⟩ := move
  split at move
  · cases move
    unfold VG.X86_64.State.store64 at store
    split at store <;> cases store
    rename_i wr
    apply Edge.access (.push r)
    intro k ext h
    have regs := mapped.mono ext
    have b := regs.write wr
    change Backed k.dmem (s.vg.gpr .rsp - 8) 8 at b
    have sp : k.regs.get64 .rsp = s.vg.gpr .rsp := h.gpr .rsp
    simp only [run, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
      sp, h.read64, MachineData.store, Width.bytesv, Width.bytes]
    erw [h.bytes.load b]
    apply transfer (.inr rfl) b.bound
    have reg' := h.write .rsp (s.vg.gpr .rsp - 8)
    exact ⟨rfl, rfl, Extends.store _ _ _ _, { reg' with }, h.bytes.store _ (n := 8) (by decide) _,
      regs.mono (Extends.store _ _ _ _)⟩
  · split at move
    · omega
    · contradiction

theorem Edge.pop (r : Gpr) (e : exec (.pop r) s = some t)
    (keep : s.vg.unknowns 0 = 0)
    (up : (s.vg.gpr .rsp).toNat < (s.vg.gpr .rsp + 8).toNat)
    (mapped : Regions t.vg base) :
    Edge base p (.regular .W64 .W64 (.pop (.reg (g r)))) s
      [.addr (s.vg.gpr .rsp)] t p.upper := by
  simp only [exec] at e
  split at e <;> try contradiction
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
  obtain ⟨v, load, u, move, rfl⟩ := e
  unfold VG.X86_64.State.load64 at load
  split at load <;> cases load
  rename_i rd
  simp only [moveSp, Option.bind_eq_some_iff] at move
  obtain ⟨n, _, move⟩ := move
  split at move
  · omega
  split at move <;> cases move
  apply Edge.access (.pop r)
  intro k ext h
  have b := h.regions _ _ rd
  have sp : k.regs.get64 .rsp = s.vg.gpr .rsp := h.gpr .rsp
  simp only [run, Instr.interp, Operation.interp, sp, MachineData.load, Width.bytes,
    h.bytes.load b, readBits, MachineData.set]
  apply transfer (.inl rfl) b.bound
  have reg' := (h.write .rsp (s.vg.gpr .rsp + 8)).write r (s.vg.mem.readW (s.vg.gpr .rsp) 64)
  refine ⟨rfl, rfl, fun _ => id, { reg' with }, ?_, mapped.mono ext⟩
  exact released h.bytes keep up

end Rind.X86_64.Ground
