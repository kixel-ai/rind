module
import Mathlib.Tactic.IntervalCases
public import Rind.X86_64.Kraken.Wide
public import Rind.X86_64.Kraken.Sha256

@[expose] public section
namespace Rind.X86_64.Ground

open VG.X86_64 (XBinOp XOp dword shufDwords)

theorem packedAdd (a b : BitVec 128) :
    BitVec.packedBinOp (simdW := .W128) .W32 (· + ·) a b = XBinOp.paddd.eval a b :=
  packDwords (dword a 0 + dword b 0) (dword a 1 + dword b 1)
    (dword a 2 + dword b 2) (dword a 3 + dword b 3)

private theorem shuffle (a : BitVec 128) (v : BitVec 8) :
    a.shuffleDwords v = shufDwords a v := by
  unfold shufDwords
  rw [← packDwords]
  change BitVec.ofBitVec32x4 (dword a (0 + (v.toNat >>> 0) % 4),
    dword a (0 + (v.toNat >>> 2) % 4), dword a (0 + (v.toNat >>> 4) % 4),
    dword a (0 + (v.toNat >>> 6) % 4)) = _
  simp

def imm8 (v : BitVec 8) : ConstExpr := .int64 (.ofBitVec (v.setWidth 64))

private theorem packedAddQ (a b : BitVec 128) :
    BitVec.packedBinOp (simdW := .W128) .W64 (· + ·) a b = XBinOp.paddq.eval a b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [packed_getLsbD]
  change j < 128 at hj
  simp only [XBinOp.eval, VG.X86_64.qword, BitVec.getLsbD_append]
  by_cases lo : j < 64
  · simp [lo, show j % 64 = j by omega, show j / 64 = 0 by omega]
  · have hi : j - 64 < 64 := by omega
    simp [lo, hi, show j % 64 = j - 64 by omega, show j / 64 = 1 by omega]
  exact hj

private theorem packedAddW (a b : BitVec 128) :
    BitVec.packedBinOp (simdW := .W128) .W16 (· + ·) a b = XBinOp.paddw.eval a b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [packed_getLsbD]
  simp only [XBinOp.eval, VG.X86_64.word, VG.X86_64.ofWords,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  interval_cases j <;> simp
  exact hj

private theorem unpackLo16 (a b : BitVec 128) :
    BitVec.unpack 16 (high := false) a b = XBinOp.punpcklwd.eval a b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  unfold BitVec.unpack
  rw [ofLanes_getLsbD _ (by decide) hj]
  simp only [XBinOp.eval, VG.X86_64.word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    BitVec.lane, VG.X86_64.ofWords, VG.X86_64.ofDwords]
  interval_cases j <;> simp

private theorem unpackHi16 (a b : BitVec 128) :
    BitVec.unpack 16 (high := true) a b = XBinOp.punpckhwd.eval a b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  unfold BitVec.unpack
  rw [ofLanes_getLsbD _ (by decide) hj]
  simp only [XBinOp.eval, VG.X86_64.word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    BitVec.lane, VG.X86_64.ofWords, VG.X86_64.ofDwords]
  interval_cases j <;> simp

private theorem unpackLo32 (a b : BitVec 128) :
    BitVec.unpack 32 (high := false) a b = XBinOp.punpckldq.eval a b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  unfold BitVec.unpack
  rw [ofLanes_getLsbD _ (by decide) hj]
  simp only [XBinOp.eval, VG.X86_64.dword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    BitVec.lane, VG.X86_64.ofWords, VG.X86_64.ofDwords]
  interval_cases j <;> simp

private theorem unpackHi32 (a b : BitVec 128) :
    BitVec.unpack 32 (high := true) a b = XBinOp.punpckhdq.eval a b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  unfold BitVec.unpack
  rw [ofLanes_getLsbD _ (by decide) hj]
  simp only [XBinOp.eval, VG.X86_64.dword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    BitVec.lane, VG.X86_64.ofWords, VG.X86_64.ofDwords]
  interval_cases j <;> simp

private theorem unpackLo64 (a b : BitVec 128) :
    BitVec.unpack 64 (high := false) a b = XBinOp.punpcklqdq.eval a b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  unfold BitVec.unpack
  rw [ofLanes_getLsbD _ (by decide) hj]
  simp only [XBinOp.eval, VG.X86_64.qword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    BitVec.lane, VG.X86_64.ofWords, VG.X86_64.ofDwords]
  interval_cases j <;> simp

private theorem unpackHi64 (a b : BitVec 128) :
    BitVec.unpack 64 (high := true) a b = XBinOp.punpckhqdq.eval a b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  unfold BitVec.unpack
  rw [ofLanes_getLsbD _ (by decide) hj]
  simp only [XBinOp.eval, VG.X86_64.qword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    BitVec.lane, VG.X86_64.ofWords, VG.X86_64.ofDwords]
  interval_cases j <;> simp


theorem imm8_bits [Kraken.Labels] (v : BitVec 8) (p : Std.Rco Int64) :
    ((imm8 v).interp! p).toBitVec.take 8 = v := by
  simp only [imm8, ConstExpr.interp!, Int64.toBitVec_ofBitVec, BitVec.take,
    ← BitVec.setWidth_eq_extractLsb' (show 8 ≤ 64 by decide)]
  simp

open VG.X86_64 (ofBytes ofWords byte word blendWords alignRight)

private theorem pack8 (f : Nat → BitVec 8) : BitVec.ofLanes 128 8 f = ofBytes f := by
  rw [← BitVec.setWidth_eq (x := ofBytes f)]
  simp only [BitVec.ofLanes, show List.range (128/8) = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] by decide,
    List.foldl_cons, List.foldl_nil, ofBytes]
  repeat' erw [BitVec.setWidth_append_eq_shiftLeft_setWidth_or]
  simp only [BitVec.shiftLeft_or_distrib,
    ← BitVec.shiftLeft_add, Nat.reduceAdd, Nat.reduceMul, BitVec.shiftLeft_zero, BitVec.zero_or]
  conv =>
    lhs
    repeat (rw [BitVec.or_comm]; rhs)
  simp only [BitVec.or_assoc]
private theorem pack16 (f : Nat → BitVec 16) : BitVec.ofLanes 128 16 f = ofWords f := by
  rw [← BitVec.setWidth_eq (x := ofWords f)]
  simp only [BitVec.ofLanes, show List.range (128/16) = [0,1,2,3,4,5,6,7] by decide,
    List.foldl_cons, List.foldl_nil, ofWords]
  repeat' erw [BitVec.setWidth_append_eq_shiftLeft_setWidth_or]
  simp only [BitVec.shiftLeft_or_distrib,
    ← BitVec.shiftLeft_add, Nat.reduceAdd, Nat.reduceMul, BitVec.shiftLeft_zero, BitVec.zero_or]
  conv =>
    lhs
    repeat (rw [BitVec.or_comm]; rhs)
  simp only [BitVec.or_assoc]
private theorem bytesCongr {f g : Nat → BitVec 8} (eq : ∀ i < 16, f i = g i) :
    ofBytes f = ofBytes g := by
  simp (disch := decide) only [ofBytes, eq]

theorem shuffledBytes (a b : BitVec 128) :
    a.shuffleBytes b = XBinOp.pshufb.eval a b := by
  unfold BitVec.shuffleBytes
  rw [pack8, XBinOp.eval]
  apply bytesCongr
  intro i hi
  simp only [BitVec.lane, byte, Nat.div_eq_of_lt hi, Nat.mul_zero, Nat.zero_add]
  rfl

theorem blendedWords (a b : BitVec 128) (n : BitVec 8) :
    a.blendWords b n = blendWords a b n := by
  unfold BitVec.blendWords
  rw [pack16]
  rfl

private theorem bytesSelf (a : BitVec 128) : ofBytes (byte a) = a := by
  unfold ofBytes byte
  repeat' rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  change a.extractLsb' 0 128 = a
  simp

set_option maxRecDepth 5000 in
private theorem alignedByte (a b : BitVec 128) (n : BitVec 8) (i : Nat) (hi : i < 16) :
    byte (alignRight a b n) i =
      (if i + n.toNat < 16 then byte b (i + n.toNat) else
       if i + n.toNat < 32 then byte a (i + n.toNat - 16) else 0) := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro j hj
  simp only [byte, alignRight, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, hj, decide_true, Bool.true_and]
  rw [decide_eq_true (by omega), Bool.true_and]
  repeat' split
  all_goals first
    | omega
    | simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and]
      congr 1
      omega
    | rw [BitVec.getLsbD_eq_getMsbD, decide_eq_false (by omega)]
      exact BitVec.getLsbD_zero.symm

theorem alignedBytes (a b : BitVec 128) (n : BitVec 8) :
    a.alignBytes b n = alignRight a b n := by
  unfold BitVec.alignBytes
  rw [pack8, ← bytesSelf (alignRight a b n)]
  apply bytesCongr
  intro i hi
  rw [alignedByte a b n i hi]
  simp only [Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi, Nat.mul_zero, Nat.zero_add, byte, BitVec.lane, VG.X86_64.ofWords, VG.X86_64.ofDwords]
  rfl

inductive Packed (d r : Xmm) : XOp → AvxOperation .W128 → Prop
  | add : Packed d r (.bin .paddd d r) (.padd .W32 (.avx (x d)) (.avx (x r)))
  | shuffle (n : BitVec 8) : Packed d r (.pshufd d r n)
      (.pshufd (.avx (x d)) (.avx (x r)) (imm8 n))
  | bytes : Packed d r (.bin .pshufb d r) (.pshufb (.avx (x d)) (.avx (x r)))
  | align (n : BitVec 8) : Packed d r (.palignr d r n)
      (.palignr (.avx (x d)) (.avx (x r)) (imm8 n))
  | blend (n : BitVec 8) : Packed d r (.pblendw d r n)
      (.pblendw (.avx (x d)) (.avx (x r)) (imm8 n))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
theorem Packed.refines {d r i j} (form : Packed d r i j) :
    Refines (.xop i) (.avx .W64 .W128 j) := by
  intro s t k h e
  simp only [VG.X86_64.exec, Option.some.injEq] at e
  subst t
  cases form <;> refine ⟨rfl, rfl, ?_⟩
  all_goals
    intro _ p
    simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
      MachineData.setAvxLegacy, h.readX, imm8_bits, Ground.shuffle, shuffledBytes, alignedBytes, blendedWords]
    try erw [packedAdd]
    exact ⟨trivial, rfl, rfl, h.writeX d _⟩



theorem pxor (d r : Xmm) : Refines (.xop (.bin .pxor d r))
    (.avx .W64 .W128 (.pxor (.avx (x d)) (.avx (x r)))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvxLegacy, h.readX, VG.X86_64.XBinOp.eval]
  exact ⟨trivial, rfl, rfl, h.writeX d _⟩

theorem pand (d r : Xmm) : Refines (.xop (.bin .pand d r))
    (.avx .W64 .W128 (.pand (.avx (x d)) (.avx (x r)))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvxLegacy, h.readX, VG.X86_64.XBinOp.eval]
  exact ⟨trivial, rfl, rfl, h.writeX d _⟩

theorem pandn (d r : Xmm) : Refines (.xop (.bin .pandn d r))
    (.avx .W64 .W128 (.pandn (.avx (x d)) (.avx (x r)))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvxLegacy, h.readX, VG.X86_64.XBinOp.eval]
  exact ⟨trivial, rfl, rfl, h.writeX d _⟩

theorem por (d r : Xmm) : Refines (.xop (.bin .por d r))
    (.avx .W64 .W128 (.por (.avx (x d)) (.avx (x r)))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvxLegacy, h.readX, VG.X86_64.XBinOp.eval]
  exact ⟨trivial, rfl, rfl, h.writeX d _⟩

theorem paddw (d r : Xmm) : Refines (.xop (.bin .paddw d r))
    (.avx .W64 .W128 (.padd .W16 (.avx (x d)) (.avx (x r)))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvxLegacy, h.readX]
  erw [packedAddW]
  exact ⟨trivial, rfl, rfl, h.writeX d _⟩

theorem paddq (d r : Xmm) : Refines (.xop (.bin .paddq d r))
    (.avx .W64 .W128 (.padd .W64 (.avx (x d)) (.avx (x r)))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvxLegacy, h.readX]
  erw [packedAddQ]
  exact ⟨trivial, rfl, rfl, h.writeX d _⟩

theorem punpcklwd (d r : Xmm) : Refines (.xop (.bin .punpcklwd d r))
    (.avx .W64 .W128 (.punpckl .W16 (.avx (x d)) (.avx (x r)))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvxLegacy, h.readX]
  erw [unpackLo16]
  exact ⟨trivial, rfl, rfl, h.writeX d _⟩

theorem punpckhwd (d r : Xmm) : Refines (.xop (.bin .punpckhwd d r))
    (.avx .W64 .W128 (.punpckh .W16 (.avx (x d)) (.avx (x r)))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvxLegacy, h.readX]
  erw [unpackHi16]
  exact ⟨trivial, rfl, rfl, h.writeX d _⟩

theorem punpckldq (d r : Xmm) : Refines (.xop (.bin .punpckldq d r))
    (.avx .W64 .W128 (.punpckl .W32 (.avx (x d)) (.avx (x r)))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvxLegacy, h.readX]
  erw [unpackLo32]
  exact ⟨trivial, rfl, rfl, h.writeX d _⟩

theorem punpckhdq (d r : Xmm) : Refines (.xop (.bin .punpckhdq d r))
    (.avx .W64 .W128 (.punpckh .W32 (.avx (x d)) (.avx (x r)))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvxLegacy, h.readX]
  erw [unpackHi32]
  exact ⟨trivial, rfl, rfl, h.writeX d _⟩

theorem punpcklqdq (d r : Xmm) : Refines (.xop (.bin .punpcklqdq d r))
    (.avx .W64 .W128 (.punpckl .W64 (.avx (x d)) (.avx (x r)))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvxLegacy, h.readX]
  erw [unpackLo64]
  exact ⟨trivial, rfl, rfl, h.writeX d _⟩

theorem punpckhqdq (d r : Xmm) : Refines (.xop (.bin .punpckhqdq d r))
    (.avx .W64 .W128 (.punpckh .W64 (.avx (x d)) (.avx (x r)))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvxLegacy, h.readX]
  erw [unpackHi64]
  exact ⟨trivial, rfl, rfl, h.writeX d _⟩


end Rind.X86_64.Ground
