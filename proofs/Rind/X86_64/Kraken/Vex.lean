module
public import Rind.X86_64.Kraken.Packed
public import Rind.X86_64.Kraken.Simd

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

/-- The encoder exchanges the inputs when that saves a VEX prefix byte. -/
def shortVex (a b : Xmm) : Bool := a.ctorIdx < 8 && 8 ≤ b.ctorIdx

theorem vpaddd (d a b : Xmm) : Refines (.vop (.vbin .vpaddd .l128 d a b))
    (.avx .W64 .W128 (.vpaddd (.avx (x d))
      (.avx (x (if shortVex a b then b else a))) (.avx (x (if shortVex a b then a else b))))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.VOp.exec, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvx, h.readX]
  erw [packedAdd]
  by_cases swap : shortVex a b
  · have comm (u v : BitVec 128) :
        VG.X86_64.XBinOp.paddd.eval u v = VG.X86_64.XBinOp.paddd.eval v u := by
      simp only [VG.X86_64.XBinOp.eval, BitVec.add_comm]
    rw [ite_eq_left swap, ite_eq_left swap, comm]
    exact ⟨trivial, rfl, rfl, h.writeV d _ _ .l128⟩
  · rw [ite_eq_right swap, ite_eq_right swap]
    exact ⟨trivial, rfl, rfl, h.writeV d _ _ .l128⟩

theorem vpshufb (d a b : Xmm) : Refines (.vop (.vbin .vpshufb .l128 d a b))
    (.avx .W64 .W128 (.vpshufb (.avx (x d)) (.avx (x a)) (.avx (x b)))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.VOp.exec, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvx, h.readX, shuffledBytes]
  exact ⟨trivial, rfl, rfl, h.writeV d _ _ .l128⟩

end Rind.X86_64.Ground
