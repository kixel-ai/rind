module
public import Rind.Aarch64.Asm
public import Rind.Aarch64.GhashNeonProduct
public import Rind.Aarch64.GhashNeonReduce
public import RindIsa.AArch64.GhashNeon
@[expose] public section

open VG VG.AArch64 Rind.AArch64.GhashNeon rind.aarch64.asm rind.vale rind.simd rind.s2n

namespace rind.aarch64.ghashNeon

private theorem zip1 (x y : BitVec 128) : VPermOp.zip1.eval .d2 x y = lo y ++ lo x := by
  simp [VPermOp.eval, VArr.lanes, VArr.ofLanes, ofVDwords, vdword, lo]

private theorem zip2 (x y : BitVec 128) : VPermOp.zip2.eval .d2 x y = hi y ++ hi x := by
  simp [VPermOp.eval, VArr.lanes, VArr.ofLanes, ofVDwords, vdword, hi]

private theorem lo_and (x y : BitVec 128) : lo (x &&& y) = lo x &&& lo y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'; simp [lo, hi']

private theorem hi_and (x y : BitVec 128) : hi (x &&& y) = hi x &&& hi y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'; simp [hi, hi']

-- Drop the ignored destination of each shift before comparing the two
-- expressions. Otherwise unfolding map2 duplicates its input at every shift.
private theorem shl_eq (x y : BitVec 128) (n : Nat) :
    VArr.d2.map2 (fun _ _ b => b <<< n) y x = shl x n := rfl

private theorem shr_eq (x y : BitVec 128) (n : Nat) :
    VArr.d2.map2 (fun _ _ b => b >>> n) y x = shr x n := rfl

/-- EOR on the low eight bytes. -/
def xor8B (x y : BitVec 128) := ((x ^^^ y).setWidth 64).setWidth 128

theorem lo_xor8B (x y : BitVec 128) : lo (xor8B x y) = lo x ^^^ lo y := by
  rw [xor8B, gcm8x192.lo_setWidth, ← lo_xor]
  rfl

/-- The loop keeps both halves of the twisted key and their XOR, and the
two pairs of masks, in registers across iterations. -/
structure Tables (s : S) (H : BitVec 128) : Prop where
  low : lo (s.vg.v .v5) = lo (ghashTwist H)
  high : lo (s.vg.v .v6) = hi (ghashTwist H)
  cross : lo (s.vg.v .v7) = lo (ghashTwist H) ^^^ hi (ghashTwist H)
  masks1 : s.vg.v .v24 = mask12
  masks2 : s.vg.v .v25 = mask34

private theorem step_eq (s : S) (H x : BitVec 128) (ht : Tables s H) :
    let y := setLane (s.vg.v .v4) 64 0 (hi x)
    finish (foldedProduct (s.vg.v .v5) x) (foldedProduct (s.vg.v .v7) (xor8B x y))
      (foldedProduct (s.vg.v .v6) y) = nistDot x H := by
  simp only [finish_eq, foldedProduct_eq, ht.low, ht.high, ht.cross, insert0, lo_xor8B, lo_append]
  have e : mulModel x (ghashTwist H) = nistDot x H := by
    apply toPoly_inj
    rw [toPoly_nistDot, ghashTwist_eq, mul_data _ _ _ (small_toPoly _) (toPoly_skBV _)]
  rw [← e, mulModel_eq_reduce]
  simp only [karaTerms, lo_xor, gcm8x192.lo_swap]
  congr 1
  · apply gcm8x192.clmul_comm
  · rw [gcm8x192.clmul_comm, BitVec.xor_comm (lo x), BitVec.xor_comm (lo (ghashTwist H))]
  · apply gcm8x192.clmul_comm

private theorem dec16 (x : BitVec 64) : adcV x (~~~(BitVec.ofNat 64 16)) true = x - 16 := by
  unfold adcV
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

set_option pp.deepTerms false in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 50000 in
/-- One iteration leaves the SP 800-38D accumulator in v0 and sets Z iff the remaining byte count is zero. -/
theorem block_correct (s : S) (H : BitVec 128) (ht : Tables s H)
    (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x2) 16) :
    ∃ s', execBlock I block s = some (s', [.addr (s.vg.gpr .x2)]) ∧
      s'.vg.v .v0 = nistDot (s.vg.v .v0 ^^^ reverseBytesQuad32 (s.vg.mem.read (s.vg.gpr .x2) 16)) H ∧
      s'.vg.gpr .x2 = s.vg.gpr .x2 + 16 ∧ s'.vg.gpr .x3 = s.vg.gpr .x3 - 16 ∧
      s'.vg.zf = decide (s.vg.gpr .x3 - 16 = 0) ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' [.v0, .v1, .v2, .v3, .v4, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23] [.x2, .x3] := by
  apply ex_of_eq
  · -- execAcc's congruence lemma leaves the list alone during the run.
    simp only [block, product, List.cons_append, List.nil_append]
    rw [execBlock_acc]
    a64_run [vop, Rind.AArch64.ldVecs, Rind.AArch64.advance,
      VArr.esize, VShiftOp.ok, VShiftOp.eval, Nat.reduceLeDiff, Bool.and_self, decide_true,
      eq_self_iff_true, ite_true, Nat.zero_add, ht.masks1, ht.masks2, zip1, zip2,
      lo_xor, hi_xor, lo_and, hi_and, lo_append, hi_append, shl_eq, shr_eq]
    rfl
  · simp [List.range_succ]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [v_addWithCarry, v_setV, ↓reduceIte, gcm8x192.ext_swap, gcm8x192.rev64b_eq,
        swap_swap]
      rw [BitVec.xor_comm (s.vg.v .v0)]
      generalize reverseBytesQuad32 (s.vg.mem.read (s.vg.gpr .x2) 16) ^^^ s.vg.v .v0 = x
      rw [← step_eq s H x ht]
      conv_rhs =>
        simp only [foldedProduct, fold, lo_xor, hi_xor]
        simp only [finish, pmull, rot, xor8B, Nat.reduceMul]
      rfl
    · simp only [gpr_addWithCarry, gpr_setV, gpr_write, reduceCtorEq, ↓reduceIte]
      rfl
    · simp only [gpr_addWithCarry, ↓reduceIte, dec16]
    · exact congrArg (fun x : BitVec 64 => decide (x = 0)) (dec16 (s.vg.gpr .x3))
    · simp only [mem_addWithCarry, mem_setV, mem_write]
    · a64_out

end rind.aarch64.ghashNeon
