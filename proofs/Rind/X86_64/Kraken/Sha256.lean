module

public import Rind.X86_64.Kraken.State

/-! The legacy SHA instructions leave bits 511:128 intact, including when
the destination aliases a source or the implicit XMM0 operand. -/

public section

namespace Rind.X86_64.Ground

open VG.X86_64 (dword ofDwords sha256Rnds2 sha256Msg2 XBinOp)

private theorem unpack (a : BitVec 128) :
    a.toBitVec32x4 = (dword a 0, dword a 1, dword a 2, dword a 3) := by rfl

theorem packDwords (a b c d : BitVec 32) :
    BitVec.ofBitVec32x4 (a, b, c, d) = ofDwords a b c d := by
  change ((((0#128 ||| (a.setWidth 128 <<< 0)) ||| (b.setWidth 128 <<< 32)) |||
    (c.setWidth 128 <<< 64)) ||| (d.setWidth 128 <<< 96)) = d ++ c ++ b ++ a
  have hp := @BitVec.setWidth_append_append_append_eq_shiftLeft_setWidth_or 32 32 32 32 128 d c b a
  simp at hp
  rw [hp, BitVec.zero_or, BitVec.shiftLeft_zero]
  have reverse (w x y z : BitVec 128) : w ||| x ||| y ||| z = z ||| y ||| x ||| w := by
    rw [BitVec.or_comm _ z, BitVec.or_comm (w ||| x) y, BitVec.or_comm w x]
    simp only [BitVec.or_assoc]
  exact reverse _ _ _ _

private theorem msg1 (a b : BitVec 128) :
    Sha256.msg1 a b = XBinOp.sha256msg1.eval a b := by
  unfold Sha256.msg1
  rw [unpack, unpack]
  exact packDwords _ _ _ _

private theorem msg2 (a b : BitVec 128) :
    Sha256.msg2 a b = sha256Msg2 a b := by
  unfold Sha256.msg2
  rw [unpack, unpack]
  exact packDwords _ _ _ _

private theorem reorder (h sigma ch wk : BitVec 32) :
    h + sigma + ch + 0 + wk = ch + sigma + wk + h := by
  rw [show (0 : BitVec 32) = 0#32 from rfl, BitVec.add_zero]
  ac_rfl

private theorem rounds (a b c : BitVec 128) :
    Sha256.rounds2 a b c = sha256Rnds2 a b c := by
  unfold Sha256.rounds2
  rw [unpack, unpack, unpack]
  dsimp only [Sha256.WorkingVars.iteration]
  rw [packDwords]
  simp only [sha256Rnds2, reorder, BitVec.add_comm (dword a 2), BitVec.add_comm (dword a 3),
    BitVec.add_comm (Sha256.Sigma0 _), ← BitVec.add_assoc]
  rfl

theorem sha256msg1 (d r : Xmm) : Refines (.xop (.bin .sha256msg1 d r))
    (.avx .W64 .W128 (.sha256msg1 (.avx (x d)) (.avx (x r)))) := by
  intro s t k h e
  change some (s.setXmm d (XBinOp.sha256msg1.eval (s.xmm d) (s.xmm r))) = some t at e
  obtain rfl := Option.some.inj e
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvxLegacy, h.readX, msg1]
  exact ⟨trivial, rfl, rfl, h.writeX d _⟩

theorem sha256msg2 (d r : Xmm) : Refines (.xop (.bin .sha256msg2 d r))
    (.avx .W64 .W128 (.sha256msg2 (.avx (x d)) (.avx (x r)))) := by
  intro s t k h e
  change some (s.setXmm d (sha256Msg2 (s.xmm d) (s.xmm r))) = some t at e
  obtain rfl := Option.some.inj e
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvxLegacy, h.readX, msg2]
  exact ⟨trivial, rfl, rfl, h.writeX d _⟩

theorem sha256rnds2 (d r : Xmm) : Refines (.xop (.sha256rnds2 d r))
    (.avx .W64 .W128 (.sha256rnds2 (.avx (x d)) (.avx (x r)))) := by
  intro s t k h e
  change some (s.setXmm d (sha256Rnds2 (s.xmm d) (s.xmm r) (s.xmm .xmm0))) = some t at e
  obtain rfl := Option.some.inj e
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  have wk : k.zmms.get (.xmm .mm0) = s.xmm .xmm0 := h.readX .xmm0
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvxLegacy, h.readX, wk, rounds]
  exact ⟨trivial, rfl, rfl, h.writeX d _⟩

end Rind.X86_64.Ground
