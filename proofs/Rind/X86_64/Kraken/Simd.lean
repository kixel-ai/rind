module
public import Rind.X86_64.Kraken.State

@[expose] public section
namespace Rind.X86_64.Ground

abbrev y (r : Xmm) := AvxReg.ymm (vec r)

variable {s : Cpu} {k : MachineData}

theorem Related.readY (h : Related s k) (r : Xmm) :
    k.zmms.get (y r) = s.ymm r := by
  simp [RegZmms.get, AvxReg.base, h.zmm, VG.X86_64.State.zmm, BitVec.take]
  exact BitVec.extractLsb'_append_eq_right

set_option exponentiation.threshold 512 in
theorem Related.writeV (h : Related s k) (r : Xmm) (lo hi : BitVec 128)
    (len : VG.X86_64.VLen) :
    Related (s.setV len r lo hi) { k with
      zmms := k.zmms.set512 (vec r) (match len with
        | .l128 => lo.setWidth 512
        | .l256 => (hi ++ lo).setWidth 512) } := by
  have low (a : Xmm) (v : BitVec 512) :
      (k.zmms.set512 (vec r) v).get512 (vec a) =
        if a = r then v else k.zmms.get512 (vec a) := by
    cases r <;> cases a <;> rfl
  have upper (a : VG.X86_64.HReg) (v : BitVec 512) :
      (k.zmms.set512 (vec r) v).get512 (high a) = k.zmms.get512 (high a) := by
    cases r <;> cases a <;> rfl
  refine { h with zmm := fun a => ?_, upper := fun a => ?_ }
  · simp only [low, h.zmm, VG.X86_64.State.zmm, VG.X86_64.State.ymm, VG.X86_64.State.setV]
    split
    · cases len
      · rw [BitVec.setWidth_eq_append (by decide)]
        exact (congrArg (· ++ lo) (BitVec.zero_append_zero (v := 256) (w := 128))).symm.trans
          BitVec.append_assoc
      · exact BitVec.setWidth_eq_append (by decide)
    · rfl
  · simp only [upper, h.upper, VG.X86_64.State.setV]

theorem movdqa (d r : Xmm) : Refines (.xop (.bin .movdqa d r))
    (.avx .W64 .W128 (.movdqa (.avx (x d)) (.avx (x r)))) := by
  intro s t k h e
  change some (s.setXmm d (s.xmm r)) = some t at e
  obtain rfl := Option.some.inj e
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvxLegacy, h.readX, true_and]
  exact ⟨rfl, rfl, h.writeX d _⟩

theorem vmovdqa (l : VG.X86_64.VLen) (d r : Xmm) : Refines (.vop (.vmovdqa l d r))
    (match l with
    | .l128 => .avx .W64 .W128 (.vmovdqa (.avx (x d)) (.avx (x r)))
    | .l256 => .avx .W64 .W256 (.vmovdqa (.avx (y d)) (.avx (y r)))) := by
  intro s t k h e
  change some (s.setV l d (s.xmm r) (s.ymmHi r)) = some t at e
  obtain rfl := Option.some.inj e
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  have w := h.writeV d (s.xmm r) (s.ymmHi r) l
  cases l
  · simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
      MachineData.setAvx, h.readX, true_and]
    exact ⟨rfl, rfl, w⟩
  · simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
      MachineData.setAvx, h.readY, true_and]
    exact ⟨rfl, rfl, w⟩

theorem vmovdqu (d r : Xmm) : RindRefines (.vmovdqu d r)
    (.avx .W64 .W256 (.vmovdqu (.avx (y d)) (.avx (y r)))) := by
  intro s t k h e
  simp only [exec, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvx, h.readY, true_and]
  exact ⟨rfl, rfl, h.writeV d (s.vg.xmm r) (s.vg.ymmHi r) .l256⟩

theorem vmovd (d : Xmm) (r : Gpr) : RindRefines (.vmovd d r)
    (.avx .W64 .W128 (.vmovIn .W32 (x d) (.reg (g r .W32)))) := by
  intro s t k h e
  simp only [exec, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, RegOrMem.interp, h.read, true_and]
  exact ⟨rfl, rfl, h.writeV d (((s.vg.gpr r).setWidth 32).setWidth 128) 0 .l128⟩

end Rind.X86_64.Ground
