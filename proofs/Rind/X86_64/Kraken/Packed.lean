module
public import Rind.X86_64.Kraken.Sha256
public import Rind.X86_64.Kraken.Wide

@[expose] public section
namespace Rind.X86_64.Ground

open VG.X86_64 (XBinOp XOp XShiftOp dword qword ofDwords shufDwords)

theorem packedAdd (a b : BitVec 128) :
    BitVec.packedBinOp (simdW := .W128) Width.W32.toLaneWidth (· + ·) a b = XBinOp.paddd.eval a b :=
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
  simp only [Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi, Nat.mul_zero, Nat.zero_add, byte, BitVec.lane]
  rfl

private theorem pack32 (f : Nat → BitVec 32) :
    BitVec.ofLanes 128 32 f = ofDwords (f 0) (f 1) (f 2) (f 3) := by
  rw [← BitVec.setWidth_eq (x := ofDwords (f 0) (f 1) (f 2) (f 3))]
  simp only [BitVec.ofLanes, show List.range (128/32) = [0,1,2,3] by decide,
    List.foldl_cons, List.foldl_nil, ofDwords]
  repeat' erw [BitVec.setWidth_append_eq_shiftLeft_setWidth_or]
  simp only [BitVec.shiftLeft_or_distrib,
    ← BitVec.shiftLeft_add, Nat.reduceAdd, Nat.reduceMul, BitVec.shiftLeft_zero, BitVec.zero_or]
  conv =>
    lhs
    repeat (rw [BitVec.or_comm]; rhs)
  simp only [BitVec.or_assoc]
private theorem pack64 (f : Nat → BitVec 64) : BitVec.ofLanes 128 64 f = f 1 ++ f 0 := by
  rw [← BitVec.setWidth_eq (x := f 1 ++ f 0)]
  simp only [BitVec.ofLanes, show List.range (128/64) = [0,1] by decide,
    List.foldl_cons, List.foldl_nil]
  erw [BitVec.setWidth_append_eq_shiftLeft_setWidth_or]
  simp only [BitVec.zero_or, Nat.reduceMul, BitVec.shiftLeft_zero]
  exact BitVec.or_comm _ _
private theorem wordsCongr {f g : Nat → BitVec 16} (eq : ∀ i < 8, f i = g i) :
    ofWords f = ofWords g := by
  simp (disch := decide) only [ofWords, eq]

theorem packedAddQ (a b : BitVec 128) :
    BitVec.packedBinOp (simdW := .W128) Width.W64.toLaneWidth (· + ·) a b = XBinOp.paddq.eval a b := by
  rw [packed_ofLanes]; exact pack64 _

theorem packedAddW (a b : BitVec 128) :
    BitVec.packedBinOp (simdW := .W128) Width.W16.toLaneWidth (· + ·) a b = XBinOp.paddw.eval a b := by
  rw [packed_ofLanes]; exact pack16 _

/-! Kraken interleaves lanes of each 16-byte block, VG each 128-bit lane. -/

theorem unpackLowD (a b : BitVec 128) :
    BitVec.unpack Width.W32.bits false a b = XBinOp.punpckldq.eval a b := by
  unfold BitVec.unpack; rw [pack32]; rfl
theorem unpackHighD (a b : BitVec 128) :
    BitVec.unpack Width.W32.bits true a b = XBinOp.punpckhdq.eval a b := by
  unfold BitVec.unpack; rw [pack32]; rfl
theorem unpackLowQ (a b : BitVec 128) :
    BitVec.unpack Width.W64.bits false a b = XBinOp.punpcklqdq.eval a b := by
  unfold BitVec.unpack; rw [pack64]; rfl
theorem unpackHighQ (a b : BitVec 128) :
    BitVec.unpack Width.W64.bits true a b = XBinOp.punpckhqdq.eval a b := by
  unfold BitVec.unpack; rw [pack64]; rfl
theorem unpackLowW (a b : BitVec 128) :
    BitVec.unpack Width.W16.bits false a b = XBinOp.punpcklwd.eval a b := by
  unfold BitVec.unpack; rw [pack16, XBinOp.eval]
  apply wordsCongr
  intro i hi
  simp only [Width.bits, BitVec.lane, word, beq_iff_eq, Bool.false_eq_true, ↓reduceIte]
  split <;> congr 1 <;> omega
theorem unpackHighW (a b : BitVec 128) :
    BitVec.unpack Width.W16.bits true a b = XBinOp.punpckhwd.eval a b := by
  unfold BitVec.unpack; rw [pack16, XBinOp.eval]
  apply wordsCongr
  intro i hi
  simp only [Width.bits, BitVec.lane, word, beq_iff_eq, ↓reduceIte]
  split <;> congr 1 <;> omega

/-! A count at least the lane width clears every lane in both models. -/

private theorem zeroDwords : ofDwords 0 0 0 0 = 0 := by decide
private theorem zeroQwords : (0 : BitVec 64) ++ (0 : BitVec 64) = (0 : BitVec 128) := by decide
private theorem zeroWords : ofWords (fun _ => 0) = 0 := by decide

theorem shiftLeftD (a : BitVec 128) (n : BitVec 8) :
    BitVec.mapLanes (simdW := .W128) Width.W32.toLaneWidth
      (fun x => if n.toNat < Width.W32.bits then x <<< n.toNat else 0) a = XShiftOp.pslld.eval a n := by
  rw [map_ofLanes, pack32]
  by_cases small : n.toNat < 32
  · simp only [XShiftOp.eval, small, show ¬ 31 < n.toNat by omega, Width.bits, ↓reduceIte]; rfl
  · simp only [XShiftOp.eval, small, show 31 < n.toNat by omega, Width.bits, ↓reduceIte, zeroDwords]
theorem shiftRightD (a : BitVec 128) (n : BitVec 8) :
    BitVec.mapLanes (simdW := .W128) Width.W32.toLaneWidth
      (fun x => if n.toNat < Width.W32.bits then x >>> n.toNat else 0) a = XShiftOp.psrld.eval a n := by
  rw [map_ofLanes, pack32]
  by_cases small : n.toNat < 32
  · simp only [XShiftOp.eval, small, show ¬ 31 < n.toNat by omega, Width.bits, ↓reduceIte]; rfl
  · simp only [XShiftOp.eval, small, show 31 < n.toNat by omega, Width.bits, ↓reduceIte, zeroDwords]
theorem shiftLeftQ (a : BitVec 128) (n : BitVec 8) :
    BitVec.mapLanes (simdW := .W128) Width.W64.toLaneWidth
      (fun x => if n.toNat < Width.W64.bits then x <<< n.toNat else 0) a = XShiftOp.psllq.eval a n := by
  rw [map_ofLanes, pack64]
  by_cases small : n.toNat < 64
  · simp only [XShiftOp.eval, small, show ¬ 63 < n.toNat by omega, Width.bits, ↓reduceIte]; rfl
  · simp only [XShiftOp.eval, small, show 63 < n.toNat by omega, Width.bits, ↓reduceIte, zeroQwords]
theorem shiftRightQ (a : BitVec 128) (n : BitVec 8) :
    BitVec.mapLanes (simdW := .W128) Width.W64.toLaneWidth
      (fun x => if n.toNat < Width.W64.bits then x >>> n.toNat else 0) a = XShiftOp.psrlq.eval a n := by
  rw [map_ofLanes, pack64]
  by_cases small : n.toNat < 64
  · simp only [XShiftOp.eval, small, show ¬ 63 < n.toNat by omega, Width.bits, ↓reduceIte]; rfl
  · simp only [XShiftOp.eval, small, show 63 < n.toNat by omega, Width.bits, ↓reduceIte, zeroQwords]
theorem shiftLeftW (a : BitVec 128) (n : BitVec 8) :
    BitVec.mapLanes (simdW := .W128) Width.W16.toLaneWidth
      (fun x => if n.toNat < Width.W16.bits then x <<< n.toNat else 0) a = XShiftOp.psllw.eval a n := by
  rw [map_ofLanes, pack16]
  by_cases small : n.toNat < 16
  · simp only [XShiftOp.eval, small, show ¬ 15 < n.toNat by omega, Width.bits, ↓reduceIte]; rfl
  · simp only [XShiftOp.eval, small, show 15 < n.toNat by omega, Width.bits, ↓reduceIte, zeroWords]
theorem shiftRightW (a : BitVec 128) (n : BitVec 8) :
    BitVec.mapLanes (simdW := .W128) Width.W16.toLaneWidth
      (fun x => if n.toNat < Width.W16.bits then x >>> n.toNat else 0) a = XShiftOp.psrlw.eval a n := by
  rw [map_ofLanes, pack16]
  by_cases small : n.toNat < 16
  · simp only [XShiftOp.eval, small, show ¬ 15 < n.toNat by omega, Width.bits, ↓reduceIte]; rfl
  · simp only [XShiftOp.eval, small, show 15 < n.toNat by omega, Width.bits, ↓reduceIte, zeroWords]

/-- VPRORQ rotates each quadword by the immediate modulo 64. -/
theorem rotateQwords (a : BitVec 128) (n : BitVec 8) :
    BitVec.mapLanes (simdW := .W128) Width.W64.toLaneWidth
      (·.rotateRight (n.toNat % Width.W64.bits)) a = VG.X86_64.rorQwords a n := by
  rw [map_ofLanes, pack64]; rfl

inductive Packed (d r : Xmm) : XOp → AvxOperation .W128 → Prop
  | add : Packed d r (.bin .paddd d r) (.padd .W32 (.avx (x d)) (.avx (x r)))
  | addQ : Packed d r (.bin .paddq d r) (.padd .W64 (.avx (x d)) (.avx (x r)))
  | addW : Packed d r (.bin .paddw d r) (.padd .W16 (.avx (x d)) (.avx (x r)))
  | xor : Packed d r (.bin .pxor d r) (.pxor (.avx (x d)) (.avx (x r)))
  | or : Packed d r (.bin .por d r) (.por (.avx (x d)) (.avx (x r)))
  | and : Packed d r (.bin .pand d r) (.pand (.avx (x d)) (.avx (x r)))
  | andn : Packed d r (.bin .pandn d r) (.pandn (.avx (x d)) (.avx (x r)))
  | lowD : Packed d r (.bin .punpckldq d r) (.punpckl .W32 (.avx (x d)) (.avx (x r)))
  | highD : Packed d r (.bin .punpckhdq d r) (.punpckh .W32 (.avx (x d)) (.avx (x r)))
  | lowQ : Packed d r (.bin .punpcklqdq d r) (.punpckl .W64 (.avx (x d)) (.avx (x r)))
  | highQ : Packed d r (.bin .punpckhqdq d r) (.punpckh .W64 (.avx (x d)) (.avx (x r)))
  | lowW : Packed d r (.bin .punpcklwd d r) (.punpckl .W16 (.avx (x d)) (.avx (x r)))
  | highW : Packed d r (.bin .punpckhwd d r) (.punpckh .W16 (.avx (x d)) (.avx (x r)))
  | shuffle (n : BitVec 8) : Packed d r (.pshufd d r n)
      (.pshufd (.avx (x d)) (.avx (x r)) (imm8 n))
  | bytes : Packed d r (.bin .pshufb d r) (.pshufb (.avx (x d)) (.avx (x r)))
  | align (n : BitVec 8) : Packed d r (.palignr d r n)
      (.palignr (.avx (x d)) (.avx (x r)) (imm8 n))
  | blend (n : BitVec 8) : Packed d r (.pblendw d r n)
      (.pblendw (.avx (x d)) (.avx (x r)) (imm8 n))

theorem Packed.refines {d r i j} (form : Packed d r i j) :
    Refines (.xop i) (.avx .W64 .W128 j) := by
  intro s t k h e
  simp only [VG.X86_64.exec, Option.some.injEq] at e
  subst t
  -- `simp` does not index these lane lemmas, so `rw` applies them.
  cases form <;> refine ⟨rfl, rfl, ?_⟩ <;> intro _ p <;>
    simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
      MachineData.setAvxLegacy, h.readX, imm8_bits, Ground.shuffle, shuffledBytes, alignedBytes,
      blendedWords] <;>
    first
    | rw [packedAdd] | rw [packedAddQ] | rw [packedAddW] | rw [unpackLowD] | rw [unpackHighD]
    | rw [unpackLowQ] | rw [unpackHighQ] | rw [unpackLowW] | rw [unpackHighW] | skip
  all_goals exact ⟨trivial, rfl, rfl, h.writeX d _⟩

/-- The legacy logical shifts by an immediate Kraken models. Both models
clear every lane when the count reaches the lane width. -/
inductive Shifted (d : Xmm) (n : BitVec 8) : XShiftOp → AvxOperation .W128 → Prop
  | leftD : Shifted d n .pslld (.psll .W32 (.avx (x d)) (.imm8 (imm8 n)))
  | rightD : Shifted d n .psrld (.psrl .W32 (.avx (x d)) (.imm8 (imm8 n)))
  | leftQ : Shifted d n .psllq (.psll .W64 (.avx (x d)) (.imm8 (imm8 n)))
  | rightQ : Shifted d n .psrlq (.psrl .W64 (.avx (x d)) (.imm8 (imm8 n)))
  | leftW : Shifted d n .psllw (.psll .W16 (.avx (x d)) (.imm8 (imm8 n)))
  | rightW : Shifted d n .psrlw (.psrl .W16 (.avx (x d)) (.imm8 (imm8 n)))

theorem Shifted.refines {d n op j} (form : Shifted d n op j) :
    Refines (.xop (.shift op d n)) (.avx .W64 .W128 j) := by
  intro s t k h e
  simp only [VG.X86_64.exec, Option.some.injEq] at e
  subst t
  cases form <;> refine ⟨rfl, rfl, ?_⟩ <;> intro _ p <;>
    simp only [Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
      AvxShiftCount.interp, MachineData.setAvxLegacy, h.readX, imm8_bits] <;>
    first
    | rw [shiftLeftD] | rw [shiftRightD] | rw [shiftLeftQ] | rw [shiftRightQ] | rw [shiftLeftW]
    | rw [shiftRightW]
  all_goals exact ⟨trivial, rfl, rfl, h.writeX d _⟩

end Rind.X86_64.Ground
