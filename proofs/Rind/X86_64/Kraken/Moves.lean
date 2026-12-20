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
  | loadZ (d : VReg) : EvMove m a (.e5Load d m)
      (.avx .W64 .W512 (.vmovdqu (.avx (.zmm (vreg d))) (.mem a)))
  | storeZ (r : VReg) : EvMove m a (.e5Store m r)
      (.avx .W64 .W512 (.vmovdqu (.mem a) (.avx (.zmm (vreg r)))))

private theorem Matches.setVy {s : Cpu} {k : MachineData} (h : Matches s k)
    (r : VReg) (v : BitVec 256) :
    Matches (s.setVy r v) (k.setAvxReg (.ymm (vreg r)) v) := by
  have rel := h.toRelated.setVy r v
  cases r <;> exact ⟨rel, h.bytes, h.regions⟩

private theorem Matches.setVzWhole {s : Cpu} {k : MachineData} (h : Matches s k)
    (r : VReg) (v : BitVec 512) :
    Matches (s.setVz r (v.extractLsb' 0 128) (v.extractLsb' 128 128)
      (v.extractLsb' 256 128) (v.extractLsb' 384 128)) (k.setAvxReg (.zmm (vreg r)) v) := by
  have rel := h.toRelated.setVzWhole r v
  cases r <;> exact ⟨rel, h.bytes, h.regions⟩

set_option exponentiation.threshold 512 in
theorem EvMove.access {m : MemOp} {w : Width} {i j}
    (move : EvMove m (address m w) i j) (hw : w.bytes = m.scale) : Access i j := by
  intro s t k h e _ p
  cases move <;>
    simp only [VG.X86_64.exec, VG.X86_64.State.load256, VG.X86_64.State.store256,
      VG.X86_64.State.load512, VG.X86_64.State.store512] at e <;>
    split at e <;> cases e
  all_goals
    rename_i r hr
    first | have b := h.regions _ _ hr | have b := h.regions.write hr
    refine ⟨s.ea m, rfl, ?_⟩
    simp only [run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
      MachineData.loadAvx, MachineData.storeAvx, MachineData.setAvx,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, h.ea m w hw p,
      AvxWidth.bytes, BitVec.zeroExtend, BitVec.setWidth_eq, h.bytes.load b, readBits,
      h.readVy, h.readVz, quad_append]
    first
    | apply transfer (.inr rfl) b.bound
      refine ⟨rfl, rfl, Extends.store _ _ _ _, { h.toRelated with }, ?_,
        h.regions.mono (Extends.store _ _ _ _)⟩
      apply h.bytes.store
      decide
    | apply transfer (.inl rfl) b.bound
      refine ⟨rfl, rfl, fun _ => id, ?_⟩
  case load => exact h.setVy r _
  case loadZ => exact h.setVzWhole r _

/-! Aligned moves keep the alignment check explicit. VG returns no state for an
unaligned address, while Kraken reports the corresponding alignment fault. -/

private theorem Matches.setAlignedV {s : Cpu} {k : MachineData} (h : Matches s k)
    (l : VG.X86_64.VLen) (r : Xmm) (bits : BitVec (wide l).bits) :
    Matches (s.setV l r (bits.extractLsb' 0 128) (bits.extractLsb' 128 128))
      (k.setAvxReg (Rind.X86_64.Ground.v l r) bits) := by
  cases l with
  | l128 =>
    have lo : bits.extractLsb' 0 128 = bits := BitVec.extractLsb'_eq_self
    have hi : bits.extractLsb' 128 128 = 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.extractLsb'_toNat]
      simp only [Nat.shiftRight_eq_div_pow]
      simp [Nat.div_eq_of_lt (by simpa using bits.isLt)]
    rw [hi, lo]
    exact ⟨h.toRelated.setV .l128 r bits 0, h.bytes, h.regions⟩
  | l256 =>
    have rel := h.toRelated.setV .l256 r (bits.extractLsb' 0 128) (bits.extractLsb' 128 128)
    have full : bits.extractLsb' 128 128 ++ bits.extractLsb' 0 128 = bits :=
      BitVec.extractLsb'_append_extractLsb'
    have rel' : Related (s.setV .l256 r (bits.extractLsb' 0 128) (bits.extractLsb' 128 128))
        (k.setAvxReg (Rind.X86_64.Ground.v .l256 r)
          (bits.extractLsb' 128 128 ++ bits.extractLsb' 0 128)) := by
      simpa only [join] using rel
    simpa only [join, full] using (show Matches (s.setV .l256 r (bits.extractLsb' 0 128)
      (bits.extractLsb' 128 128))
      (k.setAvxReg (Rind.X86_64.Ground.v .l256 r)
        (bits.extractLsb' 128 128 ++ bits.extractLsb' 0 128)) from
      ⟨rel', h.bytes, h.regions⟩)

inductive AlignedExtension (m : MemOp) (a : AddrExpr) : Rind.X86_64.Instr → _root_.Instr → Prop
  | load (d : Xmm) : AlignedExtension m a (.movdqaLoad d m)
      (.avx .W64 .W128 (.movdqa (.avx (x d)) (.mem a)))
  | store (r : Xmm) : AlignedExtension m a (.movdqaStore m r)
      (.avx .W64 .W128 (.movdqa (.mem a) (.avx (x r))))
  | loadV (l : VG.X86_64.VLen) (d : Xmm) : AlignedExtension m a (.vmovdqaLoad l d (.op m))
      (.avx .W64 (wide l) (.vmovdqa (.avx (v l d)) (.mem a)))
  | storeV (l : VG.X86_64.VLen) (r : Xmm) : AlignedExtension m a (.vmovdqaStore l m r)
      (.avx .W64 (wide l) (.vmovdqa (.mem a) (.avx (v l r))))

def ExtensionAccess (i : Rind.X86_64.Instr) (j : _root_.Instr) : Prop :=
  ∀ ⦃s t : Rind.X86_64.State⦄ ⦃k⦄, Matches s.vg k → Rind.X86_64.exec i s = some t →
    ∀ [Kraken.Labels] (p : Std.Rco Int64), ∃ a, Rind.X86_64.addrs i s = [a] ∧
      Transfer p (run j k p) a (fun out =>
        out.pc = p.upper ∧ out.data.df = k.df ∧ Extends k.dmem out.data.dmem ∧ Matches t.vg out.data)

set_option exponentiation.threshold 512 in
theorem AlignedExtension.access {m : MemOp} {w : Width} {i j}
    (move : AlignedExtension m (address m w) i j) (hw : w.bytes = m.scale) : ExtensionAccess i j := by
  intro s t k h e _ p
  cases move with
  | load d =>
    by_cases aligned : (s.vg.ea m).toNat % 16 = 0
    ·
      have e' : Option.map (fun v => { s with vg := s.vg.setXmm d v })
          (s.vg.load128 (s.vg.ea m)) = some t := by simpa [Rind.X86_64.exec, aligned] using e
      have e'' := Option.map_eq_some_iff.mp e'
      rcases e'' with ⟨v, hv, ht⟩
      simp only [VG.X86_64.State.load128] at hv
      split at hv
      · cases hv; rw [← ht]
        rename_i hr
        have b := h.regions _ _ hr
        refine ⟨s.vg.ea m, rfl, ?_⟩
        simp only [run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
          MachineData.loadAvx, MachineData.storeAvx, MachineData.setAvx, MachineData.setAvxLegacy,
          Bool.false_and, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isAligned, beq_iff_eq, aligned,
          h.ea m w hw p,
          AvxWidth.bytes, BitVec.zeroExtend, BitVec.setWidth_eq, h.bytes.load b, readBits,
          h.readX, h.readV]
        apply transfer (.inl rfl) b.bound
        refine ⟨rfl, rfl, fun _ => id, ?_⟩
        exact ⟨h.toRelated.writeX d _, h.bytes, h.regions⟩
      · contradiction
    · simp [Rind.X86_64.exec, aligned] at e
  | store r =>
    by_cases aligned : (s.vg.ea m).toNat % 16 = 0
    ·
      have e' : Option.map (fun g => { s with vg := g })
          (s.vg.store128 (s.vg.ea m) (s.vg.xmm r)) = some t := by
        simpa [Rind.X86_64.exec, aligned] using e
      have e'' := Option.map_eq_some_iff.mp e'
      rcases e'' with ⟨g, hg, ht⟩
      simp only [VG.X86_64.State.store128] at hg
      split at hg
      · cases hg; rw [← ht]
        rename_i hr
        have b := h.regions.write hr
        refine ⟨s.vg.ea m, rfl, ?_⟩
        simp only [run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
          MachineData.loadAvx, MachineData.storeAvx, MachineData.setAvx, MachineData.setAvxLegacy,
          Bool.false_and, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isAligned, beq_iff_eq, aligned,
          h.ea m w hw p,
          AvxWidth.bytes, BitVec.zeroExtend, BitVec.setWidth_eq, h.bytes.load b, readBits,
          h.readX, h.readV]
        apply transfer (.inr rfl) b.bound
        refine ⟨rfl, rfl, Extends.store _ _ _ _, { h.toRelated with }, ?_,
          h.regions.mono (Extends.store _ _ _ _)⟩
        apply h.bytes.store
        decide
      · contradiction
    · simp [Rind.X86_64.exec, aligned] at e
  | loadV l d =>
    cases l with
    | l128 =>
      let a := s.vg.ea m
      by_cases aligned : a.toNat % 16 = 0
      · have e' : Option.map (fun v => { s with vg := s.vg.setV .l128 d v 0 })
            (s.vg.load128 a) = some t := by
          simpa [Rind.X86_64.exec, Mem.ea, a, aligned] using e
        have e'' := Option.map_eq_some_iff.mp e'
        rcases e'' with ⟨v, hv, ht⟩
        have aligned'' : (s.vg.ea m).toNat % 16 = 0 := by simpa [a] using aligned
        have aligned' : ((s.vg.ea m).toNat % 16 == 0) = true := by
          exact beq_iff_eq.mpr aligned''
        simp only [VG.X86_64.State.load128] at hv
        split at hv
        · cases hv; rw [← ht]
          rename_i hr
          have b := h.regions _ _ hr
          have b' : Backed k.dmem (s.vg.ea m) 16 := by simpa [a] using b
          refine ⟨a, rfl, ?_⟩
          dsimp [a]
          simp only [run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
            MachineData.loadAvx, MachineData.storeAvx, MachineData.setAvx, MachineData.setAvxLegacy,
            Bool.false_and, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isAligned, beq_iff_eq, aligned'',
            h.ea m w hw p, AvxWidth.bytes, BitVec.zeroExtend, BitVec.setWidth_eq,
            h.bytes.load b', readBits, h.readX, h.readV]
          apply transfer (p := p) (a := s.vg.ea m) (n := 16) (.inl rfl) b'.bound
          refine ⟨rfl, rfl, fun _ => id, ?_⟩
          let bits := s.vg.mem.readW (s.vg.ea m) 128
          have hi : bits.extractLsb' 128 128 = 0 := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.extractLsb'_toNat]
            simp only [Nat.shiftRight_eq_div_pow]
            simp [Nat.div_eq_of_lt (by simpa using bits.isLt)]
          have hv := h.setAlignedV .l128 d bits
          have lo : bits.extractLsb' 0 128 = bits := BitVec.extractLsb'_eq_self
          rw [lo, hi] at hv
          change Matches (s.vg.setV .l128 d (s.vg.mem.readW (s.vg.ea m) 128) 0)
            (k.setAvxReg (v .l128 d) (s.vg.mem.readW (s.vg.ea m) 128)) at hv
          simpa [VG.Mem.readW, BitVec.setWidth_eq] using hv
        · contradiction
      · have h' := e
        simp [Rind.X86_64.exec, Rind.X86_64.Mem.ea, a, aligned] at h'
    | l256 =>
      let a := s.vg.ea m
      by_cases aligned : a.toNat % 32 = 0
      · have e' : Option.map (fun v => { s with vg :=
              (s.vg.setV .l256 d (v.extractLsb' 0 128) (v.extractLsb' 128 128)) })
            (s.vg.load256 a) = some t := by
          simpa [Rind.X86_64.exec, Mem.ea, a, aligned] using e
        have e'' := Option.map_eq_some_iff.mp e'
        rcases e'' with ⟨v, hv, ht⟩
        have aligned'' : (s.vg.ea m).toNat % 32 = 0 := by simpa [a] using aligned
        have aligned' : ((s.vg.ea m).toNat % 32 == 0) = true := by
          exact beq_iff_eq.mpr aligned''
        simp only [VG.X86_64.State.load256] at hv
        split at hv
        · cases hv; rw [← ht]
          rename_i hr
          have b := h.regions _ _ hr
          have b' : Backed k.dmem (s.vg.ea m) 32 := by simpa [a] using b
          refine ⟨a, rfl, ?_⟩
          dsimp [a]
          simp only [run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
            MachineData.loadAvx, MachineData.storeAvx, MachineData.setAvx, MachineData.setAvxLegacy,
            Bool.false_and, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isAligned, beq_iff_eq, aligned'',
            h.ea m w hw p, AvxWidth.bytes, BitVec.zeroExtend, BitVec.setWidth_eq,
            h.bytes.load b', readBits, h.readX, h.readV]
          apply transfer (p := p) (a := s.vg.ea m) (n := 32) (.inl rfl) b'.bound
          refine ⟨rfl, rfl, fun _ => id, ?_⟩
          simpa [VG.Mem.readW, BitVec.setWidth_eq] using
            (h.setAlignedV .l256 d (s.vg.mem.readW (s.vg.ea m) 256))
        · contradiction
      · have h' := e
        simp [Rind.X86_64.exec, Rind.X86_64.Mem.ea, a, aligned] at h'
  | storeV l r =>
    cases l with
    | l128 =>
      let a := s.vg.ea m
      by_cases aligned : a.toNat % 16 = 0
      · have e' : Option.map (fun g => { s with vg := g })
            (s.vg.store128 a (s.vg.xmm r)) = some t := by
          simpa [Rind.X86_64.exec, a, aligned] using e
        have e'' := Option.map_eq_some_iff.mp e'
        rcases e'' with ⟨g, hg, ht⟩
        have aligned'' : (s.vg.ea m).toNat % 16 = 0 := by simpa [a] using aligned
        have aligned' : (a.toNat % 16 == 0) = true := beq_iff_eq.mpr aligned
        simp only [VG.X86_64.State.store128] at hg
        split at hg
        · cases hg; rw [← ht]
          rename_i hr
          have b := h.regions.write hr
          have b' : Backed k.dmem (s.vg.ea m) 16 := by simpa [a] using b
          refine ⟨a, rfl, ?_⟩
          dsimp [a]
          simp only [run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
            MachineData.loadAvx, MachineData.storeAvx, MachineData.setAvx, MachineData.setAvxLegacy,
            Bool.false_and, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isAligned, beq_iff_eq, aligned'',
            h.ea m w hw p, AvxWidth.bytes, BitVec.zeroExtend, BitVec.setWidth_eq,
            h.bytes.load b', readBits, h.readX, h.readV]
          apply transfer (p := p) (a := s.vg.ea m) (n := 16) (.inr rfl) b'.bound
          refine ⟨rfl, rfl, Extends.store _ _ _ _, { h.toRelated with }, ?_,
            h.regions.mono (Extends.store _ _ _ _)⟩
          apply h.bytes.store
          decide
        · contradiction
      · simp [Rind.X86_64.exec, a, aligned] at e
    | l256 =>
      let a := s.vg.ea m
      by_cases aligned : a.toNat % 32 = 0
      · have e' : Option.map (fun g => { s with vg := g })
            (s.vg.store256 a (s.vg.ymm r)) = some t := by
          simpa [Rind.X86_64.exec, a, aligned] using e
        have e'' := Option.map_eq_some_iff.mp e'
        rcases e'' with ⟨g, hg, ht⟩
        have aligned'' : (s.vg.ea m).toNat % 32 = 0 := by simpa [a] using aligned
        have aligned' : (a.toNat % 32 == 0) = true := beq_iff_eq.mpr aligned
        simp only [VG.X86_64.State.store256] at hg
        split at hg
        · cases hg; rw [← ht]
          rename_i hr
          have b := h.regions.write hr
          have b' : Backed k.dmem (s.vg.ea m) 32 := by simpa [a] using b
          refine ⟨a, rfl, ?_⟩
          dsimp [a]
          simp only [run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
            MachineData.loadAvx, MachineData.storeAvx, MachineData.setAvx, MachineData.setAvxLegacy,
            Bool.false_and, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isAligned, beq_iff_eq, aligned'',
            h.ea m w hw p, AvxWidth.bytes, BitVec.zeroExtend, BitVec.setWidth_eq,
            h.bytes.load b', readBits, h.readX, h.readV]
          apply transfer (p := p) (a := s.vg.ea m) (n := 32) (.inr rfl) b'.bound
          refine ⟨rfl, rfl, Extends.store _ _ _ _, { h.toRelated with }, ?_,
            h.regions.mono (Extends.store _ _ _ _)⟩
          apply h.bytes.store
          decide
        · contradiction
      · simp [Rind.X86_64.exec, a, aligned] at e
  all_goals
    rename_i r hr
    first | have b := h.regions _ _ hr | have b := h.regions.write hr
    refine ⟨s.vg.ea m, rfl, ?_⟩
    simp only [run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
      MachineData.loadAvx, MachineData.storeAvx, MachineData.setAvx, MachineData.setAvxLegacy,
      Bool.false_and, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h.ea m w hw p,
      AvxWidth.bytes, BitVec.zeroExtend, BitVec.setWidth_eq, h.bytes.load b, readBits,
      h.readX, h.readV]
    first
    | apply transfer (.inr rfl) b.bound
      refine ⟨rfl, rfl, Extends.store _ _ _ _, { h.toRelated with }, ?_,
        h.regions.mono (Extends.store _ _ _ _)⟩
      apply h.bytes.store
      decide
    | apply transfer (.inl rfl) b.bound
      refine ⟨rfl, rfl, fun _ => id, ?_⟩
  all_goals first
    | exact ⟨h.toRelated.writeX _ _, h.bytes, h.regions⟩
    | exact h.setAlignedV _ _

end Rind.X86_64.Ground
