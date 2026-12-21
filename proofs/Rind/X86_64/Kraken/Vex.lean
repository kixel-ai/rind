module
public import Rind.X86_64.Kraken.Packed
public import Rind.X86_64.Kraken.Simd
public import Rind.X86_64.Kraken.Wide

@[expose] public section
namespace Rind.X86_64.Ground

set_option exponentiation.threshold 512 in
theorem vzeroupper : Refines (.vop .vzeroupper) (.avx .W64 .W128 .vzeroupper) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.VOp.exec, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, AvxOperation.interp, Kraken.Effects.All]
  refine ⟨trivial, trivial, trivial, { h with zmm := ?_, upper := ?_ }⟩
  · intro r
    have clear : k.zmms.zeroUpper.get512 (vec r) = (k.zmms.get (x r)).setWidth 512 := by
      cases r <;> rfl
    dsimp only
    rw [clear, h.readX, BitVec.setWidth_eq_append (by decide)]
    exact (congrArg (· ++ s.xmm r) (BitVec.zero_append_zero (v := 256) (w := 128))).symm.trans
      BitVec.append_assoc
  · intro r
    have same : k.zmms.zeroUpper.get512 (high r) = k.zmms.get512 (high r) := by
      cases r <;> rfl
    exact same.trans (h.upper r)

/-- Kraken's operand width for a VEX length. -/
abbrev wide : VG.X86_64.VLen → AvxWidth
  | .l128 => .W128
  | .l256 => .W256

/-- Kraken's register of a VEX length. -/
abbrev v : (l : VG.X86_64.VLen) → Xmm → AvxReg (wide l)
  | .l128, r => x r
  | .l256, r => y r

/-- A VEX value from its 128-bit lanes. VEX.128 has no upper lane. -/
def join : (l : VG.X86_64.VLen) → BitVec 128 → BitVec 128 → BitVec (wide l).bits
  | .l128, lo, _ => lo
  | .l256, lo, hi => hi ++ lo

variable {s : Cpu} {k : MachineData}

theorem Related.readV (h : Related s k) (l : VG.X86_64.VLen) (r : Xmm) :
    k.zmms.get (v l r) = join l (s.lane r 0) (s.lane r 1) := by
  cases l
  · exact h.readX r
  · exact h.readY r

theorem Related.setV (h : Related s k) (l : VG.X86_64.VLen) (r : Xmm) (lo hi : BitVec 128) :
    Related (s.setV l r lo hi) (k.setAvxReg (v l r) (join l lo hi)) := by
  cases l <;> exact h.writeV r lo hi _

/-- Apply a 128-bit operation to each lane of `join`, as VG does. -/
theorem join_packed (l : VG.X86_64.VLen) {lw : LaneWidth}
    (op : BitVec lw.bits → BitVec lw.bits → BitVec lw.bits)
    (h₁ : lw.bits < (wide l).bits) (h₂ : lw.bits < AvxWidth.W128.bits) (a0 a1 b0 b1 : BitVec 128) :
    BitVec.packedBinOp lw op (join l a0 a1) (join l b0 b1) h₁ =
      join l (BitVec.packedBinOp lw op a0 b0 h₂) (BitVec.packedBinOp lw op a1 b1 h₂) := by
  cases l
  · rfl
  · have := packed_append (sw := .W256) (sw' := .W128) rfl op h₁ h₂ a1 a0 b1 b0
    simp only [BitVec.cast_eq] at this
    exact this

theorem join_shuffle (l : VG.X86_64.VLen) (a0 a1 m0 m1 : BitVec 128) :
    (join l a0 a1).shuffleBytes (join l m0 m1) = join l (a0.shuffleBytes m0) (a1.shuffleBytes m1) := by
  cases l
  · rfl
  · exact shuffle_append a1 m1 a0 m0 rfl

theorem join_ternary (l : VG.X86_64.VLen) (a0 a1 b0 b1 c0 c1 : BitVec 128) (imm : BitVec 8) :
    BitVec.ternaryLogic (join l a0 a1) (join l b0 b1) (join l c0 c1) imm =
      join l (BitVec.ternaryLogic a0 b0 c0 imm) (BitVec.ternaryLogic a1 b1 c1 imm) := by
  cases l
  · rfl
  · exact ternary_append a1 b1 c1 a0 b0 c0 imm

/-- The encoder exchanges the inputs when that saves a VEX prefix byte. -/
def shortVex (a b : Xmm) : Bool := a.ctorIdx < 8 && 8 ≤ b.ctorIdx

theorem vpaddd (l : VG.X86_64.VLen) (d a b : Xmm) : Refines (.vop (.vbin .vpaddd l d a b))
    (.avx .W64 (wide l) (.vpadd .W32 (.avx (v l d))
      (.avx (v l (if shortVex a b then b else a))) (.avx (v l (if shortVex a b then a else b))))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.VOp.exec, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvx, h.readV]
  have comm (u w : BitVec 128) :
      VG.X86_64.XBinOp.paddd.eval u w = VG.X86_64.XBinOp.paddd.eval w u := by
    simp only [VG.X86_64.XBinOp.eval, BitVec.add_comm]
  by_cases swap : shortVex a b
  · simp only [swap, ↓reduceIte]
    rw [join_packed l _ _ (by decide), packedAdd, packedAdd, comm, comm (s.lane b 1)]
    exact ⟨trivial, rfl, rfl, h.setV l d _ _⟩
  · simp only [swap, Bool.false_eq_true, ↓reduceIte]
    rw [join_packed l _ _ (by decide), packedAdd, packedAdd]
    exact ⟨trivial, rfl, rfl, h.setV l d _ _⟩

theorem vpshufb (l : VG.X86_64.VLen) (d a b : Xmm) : Refines (.vop (.vbin .vpshufb l d a b))
    (.avx .W64 (wide l) (.vpshufb (.avx (v l d)) (.avx (v l a)) (.avx (v l b)))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.VOp.exec, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvx, h.readV, join_shuffle, shuffledBytes]
  exact ⟨trivial, rfl, rfl, h.setV l d _ _⟩

open VG.X86_64 (XShiftOp dword)

private theorem join_map (l : VG.X86_64.VLen) (f : BitVec 32 → BitVec 32)
    (h : LaneWidth.W32.bits < (wide l).bits) (lo hi : BitVec 128) :
    BitVec.mapLanes .W32 f (join l lo hi) h =
      join l (lo.mapLanes .W32 f) (hi.mapLanes .W32 f) :=
  join_packed l (lw := .W32) (fun x _ => f x) h (by decide) lo hi 0 0

private theorem shiftDwords (a : BitVec 128) (n : BitVec 8) :
    BitVec.mapLanes (simdW := .W128) .W32 (fun x => if n.toNat < 32 then x >>> n.toNat else 0#32) a =
      XShiftOp.psrld.eval a n := by
  by_cases small : n.toNat < 32
  · simp only [small, ↓reduceIte, XShiftOp.eval, show ¬31 < n.toNat by omega]
    exact packDwords (dword a 0 >>> n.toNat) (dword a 1 >>> n.toNat)
      (dword a 2 >>> n.toNat) (dword a 3 >>> n.toNat)
  · simp only [small, ↓reduceIte, XShiftOp.eval, show 31 < n.toNat by omega]
    exact (packDwords 0 0 0 0).trans (by decide)

/-- VPSRLD uses the full immediate, zeroing every dword for counts above 31. -/
theorem vpsrld (l : VG.X86_64.VLen) (d r : Xmm) (n : BitVec 8) :
    Refines (.vop (.vshift .psrld l d r n))
      (.avx .W64 (wide l) (.vpsrl .W32 (.avx (v l d)) (.avx (v l r)) (.imm8 (imm8 n)))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.VOp.exec, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
    AvxShiftCount.interp, MachineData.setAvx, h.readV, imm8_bits, join_map]
  rw [← shiftDwords, ← shiftDwords]
  exact ⟨trivial, rfl, rfl, h.setV l d _ _⟩

/-- EVEX.128 and EVEX.256 (AVX512VL). The destination is also the first input. -/
theorem vpternlogd (l : VG.X86_64.VLen) (d a b : Xmm) (n : BitVec 8) :
    Refines (.vop (.vpternlogd l d a b n))
      (.avx .W64 (wide l) (.vpternlogd (.avx (v l d)) (.avx (v l a)) (.avx (v l b)) (imm8 n))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.VOp.exec, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvx, h.readV, imm8_bits, join_ternary, ternlog_eq]
  exact ⟨trivial, rfl, rfl, h.setV l d _ _⟩

/-- `vmovq xmm, r64` (VEX.128.66.0F.W1 6E). -/
theorem vmovq (d : Xmm) (r : Gpr) : Refines (.vop (.vmovq d r))
    (.avx .W64 .W128 (.vmovIn .W64 (x d) (.reg (g r)))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.VOp.exec, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, RegOrMem.interp, h.read64]
  have low : (0 : BitVec 64) ++ s.gpr r = (s.gpr r).setWidth 128 := by
    rw [BitVec.setWidth_eq_append (by decide)]; rfl
  rw [low]
  exact ⟨trivial, rfl, rfl, h.setV .l128 d _ 0⟩



end Rind.X86_64.Ground
