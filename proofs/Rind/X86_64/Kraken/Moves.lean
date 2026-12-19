module
public import Rind.X86_64.Kraken.Memory
public import Rind.X86_64.Kraken.Evex

@[expose] public section
namespace Rind.X86_64.Ground
theorem readBits {n} (v : BitVec n) (w : Nat) :
    BitVec.ofInt w (Int.ofNat v.toNat) = v.setWidth w := by
  change BitVec.ofInt w (↑v.toNat) = _
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]

/-- Memory forms, indexed by the source instruction and Kraken AST. -/
inductive Move (m : MemOp) (a : AddrExpr) : VG.X86_64.Instr → _root_.Instr → Prop
  | load (d : Gpr) : Move m a (.mov d (.mem m))
      (.regular .W64 .W64 (.mov (.reg (g d)) (.mem a)))
  | load32 (d : Gpr) : Move m a (.mov32 d (.mem m))
      (.regular .W64 .W32 (.mov (.reg (g d .W32)) (.mem a)))
  | load8 (d : Gpr) : Move m a (.movzx8 d m)
      (.regular .W64 .W32 (.movzx (.reg (g d .W32)) (.mem (w := .W8) a)))
  | load16 (d : Gpr) : Move m a (.movzx16 d m)
      (.regular .W64 .W32 (.movzx (.reg (g d .W32)) (.mem (w := .W16) a)))
  | loadX (d : Xmm) : Move m a (.movdquLoad d m)
      (.avx .W64 .W128 (.movdqu (.avx (x d)) (.mem a)))
  | loadV (d : Xmm) : Move m a (.vmovdquLoad .l128 d m)
      (.avx .W64 .W128 (.vmovdqu (.avx (x d)) (.mem a)))
  | loadY (d : Xmm) : Move m a (.vmovdquLoad .l256 d m)
      (.avx .W64 .W256 (.vmovdqu (.avx (y d)) (.mem a)))
  | store (r : Gpr) : Move m a (.store m r)
      (.regular .W64 .W64 (.mov (.mem a) (.reg (g r))))
  | store32 (r : Gpr) : Move m a (.store32 m r)
      (.regular .W64 .W32 (.mov (.mem a) (.reg (g r .W32))))
  | store8 (r : Gpr) : Move m a (.store8 m r)
      (.regular .W64 .W8 (.mov (.mem a) (.reg (g r .W8))))
  | store16 (r : Gpr) : Move m a (.store16 m r)
      (.regular .W64 .W16 (.mov (.mem a) (.reg (g r .W16))))
  | storeX (r : Xmm) : Move m a (.movdquStore m r)
      (.avx .W64 .W128 (.movdqu (.mem a) (.avx (x r))))
  | storeV (r : Xmm) : Move m a (.vmovdquStore .l128 m r)
      (.avx .W64 .W128 (.vmovdqu (.mem a) (.avx (x r))))
  | storeY (r : Xmm) : Move m a (.vmovdquStore .l256 m r)
      (.avx .W64 .W256 (.vmovdqu (.mem a) (.avx (y r))))
  | loadZ (d : Xmm) : Move m a (.vmovdqu32Load d m)
      (.avx .W64 .W512 (.vmovdqu32 (.avx (z d)) (.mem a)))
  | storeZ (r : Xmm) : Move m a (.vmovdqu32Store m r)
      (.avx .W64 .W512 (.vmovdqu32 (.mem a) (.avx (z r))))

set_option exponentiation.threshold 512 in
theorem Move.access {m : MemOp} {w : Width} {i j}
    (move : Move m (address m w) i j) (hw : w.bytes = m.scale) : Access i j := by
  intro s t k h e _ p
  cases move <;>
    simp only [VG.X86_64.exec, VG.X86_64.readSrc, VG.X86_64.readSrc32,
      VG.X86_64.State.load8, VG.X86_64.State.load16, VG.X86_64.State.load32,
      VG.X86_64.State.load64, VG.X86_64.State.load128, VG.X86_64.State.load256,
      VG.X86_64.State.load512, VG.X86_64.State.store8, VG.X86_64.State.store16,
      VG.X86_64.State.store32, VG.X86_64.State.store64, VG.X86_64.State.store128,
      VG.X86_64.State.store256, VG.X86_64.State.store512] at e <;>
    split at e <;> cases e
  all_goals
    rename_i r hr
    first | have b := h.regions _ _ hr | have b := h.regions.write hr
    refine ⟨s.ea m, rfl, ?_⟩
    simp only [run, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
      AvxOperation.interp, AvxRegOrMem.interp, MachineData.loadAvx, MachineData.storeAvx,
      MachineData.setAvxLegacy, MachineData.setAvx, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      h.ea m w hw p, h.read, h.readX, h.readY, h.readZ, MachineData.load, MachineData.store,
      MachineData.set, Width.bytes, AvxWidth.bytes, BitVec.zeroExtend, BitVec.setWidth_eq,
      h.bytes.load b, readBits]
    first
    | apply transfer (.inr rfl) b.bound
      refine ⟨rfl, rfl, Extends.store _ _ _ _, { h.toRelated with }, ?_,
        h.regions.mono (Extends.store _ _ _ _)⟩
      apply h.bytes.store
      decide
    | apply transfer (.inl rfl) b.bound
      refine ⟨rfl, rfl, fun _ => id, ?_, h.bytes, h.regions⟩
  all_goals try first
    | exact h.write r _
    | exact h.writeX r _
    | exact h.writeV r _ 0 .l128
  case load8 =>
    have one : s.mem.read (s.ea m) 1 = s.mem (s.ea m) := by
      simp [VG.Mem.read]
      exact BitVec.zero_width_append _ _
    rw [one]
    exact h.write r _
  case loadY =>
    let v := s.mem.readW (s.ea m) 256
    have wr := h.writeV r (v.extractLsb' 0 128) (v.extractLsb' 128 128) .l256
    dsimp only at wr
    rw [BitVec.extractLsb'_append_extractLsb'] at wr
    exact wr
  case loadZ =>
    let v := s.mem.readW (s.ea m) 512
    have wr := h.setZ r (v.extractLsb' 0 128) (v.extractLsb' 128 128) (v.extractLsb' 256 128)
      (v.extractLsb' 384 128)
    rw [quad_extract] at wr
    exact wr

open VG.X86_64 (VReg)

inductive EvMove (m : MemOp) (a : AddrExpr) : VG.X86_64.Instr → _root_.Instr → Prop
  | load (d : VReg) : EvMove m a (.evLoad d m)
      (.avx .W64 .W256 (.vmovdqu (.avx (.ymm (vreg d))) (.mem a)))
  | store (r : VReg) : EvMove m a (.evStore m r)
      (.avx .W64 .W256 (.vmovdqu (.mem a) (.avx (.ymm (vreg r)))))

theorem EvMove.access {m : MemOp} {w : Width} {i j}
    (move : EvMove m (address m w) i j) (hw : w.bytes = m.scale) : Access i j := by
  cases move with
  | load d =>
    cases d with
    | lo d =>
      intro s t k h e _ p
      simp only [VG.X86_64.exec, VG.X86_64.State.load256, VG.X86_64.State.setVy,
        VG.X86_64.State.setV] at e
      split at e <;> cases e
      rename_i r hr
      have b := h.regions _ _ hr
      refine ⟨s.ea m, rfl, ?_⟩
      simp only [run, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
        AvxOperation.interp, AvxRegOrMem.interp, MachineData.loadAvx, MachineData.setAvx,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, h.ea m w hw p, h.readVy,
        MachineData.load, Width.bytes, AvxWidth.bytes, BitVec.zeroExtend, BitVec.setWidth_eq,
        h.bytes.load b, readBits]
      apply transfer (.inl rfl) b.bound
      refine ⟨rfl, rfl, fun _ => id, ?_, h.bytes, h.regions⟩
      simpa [VG.Mem.readW, VG.X86_64.State.setVy, VG.X86_64.State.setV] using
        h.toRelated.setVy (.lo d) _
    | hi d =>
      intro s t k h e _ p
      simp only [VG.X86_64.exec, VG.X86_64.State.load256, VG.X86_64.State.setVy,
        VG.X86_64.State.setV] at e
      split at e <;> cases e
      rename_i r hr
      have b := h.regions _ _ hr
      refine ⟨s.ea m, rfl, ?_⟩
      simp only [run, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
        AvxOperation.interp, AvxRegOrMem.interp, MachineData.loadAvx, MachineData.setAvx,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, h.ea m w hw p, h.readVy,
        MachineData.load, Width.bytes, AvxWidth.bytes, BitVec.zeroExtend, BitVec.setWidth_eq,
        h.bytes.load b, readBits]
      apply transfer (.inl rfl) b.bound
      refine ⟨rfl, rfl, fun _ => id, ?_, h.bytes, h.regions⟩
      simpa [VG.Mem.readW, VG.X86_64.State.setVy, VG.X86_64.State.setV] using
        h.toRelated.setVy (.hi d) _
  | store r =>
    cases r with
    | lo r =>
      intro s t k h e _ p
      simp only [VG.X86_64.exec, VG.X86_64.State.store256, VG.X86_64.State.vy,
        VG.X86_64.State.ymm] at e
      split at e <;> cases e
      rename_i hr
      have b := h.regions.write hr
      refine ⟨s.ea m, rfl, ?_⟩
      simp only [run, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
        AvxOperation.interp, AvxRegOrMem.interp, MachineData.storeAvx, MachineData.setAvx,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, h.ea m w hw p, h.readVy,
        MachineData.store, Width.bytes, AvxWidth.bytes, BitVec.zeroExtend, BitVec.setWidth_eq]
      rw [h.bytes.load b]
      apply transfer (.inr rfl) b.bound
      refine ⟨rfl, rfl, Extends.store _ _ _ _, { h.toRelated with }, ?_,
        h.regions.mono (Extends.store _ _ _ _)⟩
      apply h.bytes.store
      decide
    | hi r =>
      intro s t k h e _ p
      simp only [VG.X86_64.exec, VG.X86_64.State.store256, VG.X86_64.State.vy,
        VG.X86_64.State.ymm] at e
      split at e <;> cases e
      rename_i hr
      have b := h.regions.write hr
      refine ⟨s.ea m, rfl, ?_⟩
      simp only [run, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
        AvxOperation.interp, AvxRegOrMem.interp, MachineData.storeAvx, MachineData.setAvx,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, h.ea m w hw p, h.readVy,
        MachineData.store, Width.bytes, AvxWidth.bytes, BitVec.zeroExtend, BitVec.setWidth_eq]
      rw [h.bytes.load b]
      apply transfer (.inr rfl) b.bound
      refine ⟨rfl, rfl, Extends.store _ _ _ _, { h.toRelated with }, ?_,
        h.regions.mono (Extends.store _ _ _ _)⟩
      apply h.bytes.store
      decide

end Rind.X86_64.Ground
