import Rind.X86_64.GcmInitAvx2
import RindIsa.X86_64.AesGcmAvx2

open VG VG.X86_64 rind.x86_64.gcm_init_avx2 rind.x86_64.asm rind.simd rind.vale
open Rind.X86_64.AesGcmAvx2

/-!
# The AVX2 update kernels' shared GHASH tail

Each lane accumulates the low, cross, and high terms of its carry-less
products. The last reduction folds those terms modulo the reflected GHASH
polynomial and XORs the lane results into the accumulator for the store.
-/

namespace rind.x86_64.aesgcmavx2asm

/-- Both tails use the same two-block carry-less multiply and accumulation. -/
theorem mul_one_vec_eq :
    DecUpdate.ghashMulOneVecUnreduced = EncUpdate.ghashMulOneVecUnreduced := rfl

/-- The three unreduced schoolbook products in each lane after one pair of blocks. -/
theorem mul_one_vec_run (s : Rind.X86_64.State) :
    ∃ out, execBlock Rind.X86_64.isa EncUpdate.ghashMulOneVecUnreduced s = some (out, []) ∧
      Keeps s out ∧ out.vg.mem = s.vg.mem ∧
      ∀ i < 2,
        let x := s.vg.lane .xmm12 i
        let h := s.vg.lane .xmm2 i
        out.vg.lane .xmm5 i = s.vg.lane .xmm5 i ^^^ rind.simd.clmul (lo x) (lo h) ∧
        out.vg.lane .xmm6 i =
          s.vg.lane .xmm6 i ^^^ rind.simd.clmul (hi x) (lo h) ^^^ rind.simd.clmul (lo x) (hi h) ∧
        out.vg.lane .xmm7 i = s.vg.lane .xmm7 i ^^^ rind.simd.clmul (hi x) (hi h) := by
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [EncUpdate.ghashMulOneVecUnreduced, v]
    rfl
  · refine ⟨by keeps, by simp only [vexec_mem], ?_⟩
    intro i hi
    interval_cases i <;> dsimp only <;> lanes <;> simp only [and_true]

private def foldLane (low cross high : BitVec 128) : BitVec 128 :=
  let middle := cross ^^^ swap low ^^^ rind.simd.clmul c64 (lo low)
  high ^^^ swap middle ^^^ rind.simd.clmul c64 (lo middle)

private theorem foldLane_eq (l m h : BitVec 128) :
    foldLane l m h = reduceModel l (m ^^^ l ^^^ h) h := by
  have hm : (m ^^^ l ^^^ h) ^^^ l ^^^ h = m := by
    calc
      _ = m ^^^ ((l ^^^ h) ^^^ (l ^^^ h)) := by ac_rfl
      _ = m := by simp
  simp only [foldLane, reduceModel, hm]

private theorem gfpoly_eq : Rind.X86_64.static128 gfpoly = some gfv := rfl

/-- The encrypting and decrypting tails share the same reduction instructions. -/
theorem reduction_eq : DecUpdate.reduction = EncUpdate.reduction := rfl

/-- The shared reduction reads one static and returns the XOR of the two
lanes' reductions in `xmm1`. -/
theorem reduction_run (s : Rind.X86_64.State) :
    ∃ out, execBlock Rind.X86_64.isa EncUpdate.reduction s = some (out, [.addr 0]) ∧
      Keeps s out ∧ out.vg.mem = s.vg.mem ∧
      out.vg.lane .xmm1 0 =
        reduceModel (s.vg.lane .xmm5 0)
          (s.vg.lane .xmm6 0 ^^^ s.vg.lane .xmm5 0 ^^^ s.vg.lane .xmm7 0) (s.vg.lane .xmm7 0) ^^^
        reduceModel (s.vg.lane .xmm5 1)
          (s.vg.lane .xmm6 1 ^^^ s.vg.lane .xmm5 1 ^^^ s.vg.lane .xmm7 1) (s.vg.lane .xmm7 1) := by
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [EncUpdate.reduction, v, gfpoly_eq]
    rfl
  · refine ⟨by keeps, by simp only [vexec_mem, setV_mem], ?_⟩
    lanes
    rw [← foldLane_eq, ← foldLane_eq]
    exact BitVec.xor_comm _ _

/-- With no pending terms, the two-block tail computes GHASH from the
supplied accumulator, using the table's last two powers. -/
theorem ghash_two_blocks_run (s : Rind.X86_64.State) (h c x y : BitVec 128)
    (hx : s.vg.lane .xmm12 0 = c ^^^ x) (hy : s.vg.lane .xmm12 1 = y)
    (hh₀ : s.vg.lane .xmm2 0 = pw h 2) (hh₁ : s.vg.lane .xmm2 1 = pw h 1)
    (hz : ∀ i < 2, s.vg.lane .xmm5 i = 0#128 ∧ s.vg.lane .xmm6 i = 0#128 ∧ s.vg.lane .xmm7 i = 0#128) :
    ∃ out,
      execBlock Rind.X86_64.isa (EncUpdate.ghashMulOneVecUnreduced ++ EncUpdate.reduction) s =
        some (out, [.addr 0]) ∧ Keeps s out ∧ out.vg.mem = s.vg.mem ∧
      toPoly (out.vg.lane .xmm1 0) = ghashPoly (toPoly h) (toPoly c) [toPoly x, toPoly y] := by
  obtain ⟨acc, he, keep, mem, lanesEq⟩ := mul_one_vec_run s
  obtain ⟨out, he', keep', mem', hr⟩ := reduction_run acc
  refine ⟨out, execBlock_app he he', keep.trans keep', mem'.trans mem, ?_⟩
  obtain ⟨hl₀, hm₀, hh₀'⟩ := lanesEq 0 (by decide)
  obtain ⟨hl₁, hm₁, hh₁'⟩ := lanesEq 1 (by decide)
  obtain ⟨zl₀, zm₀, zh₀⟩ := hz 0 (by decide)
  obtain ⟨zl₁, zm₁, zh₁⟩ := hz 1 (by decide)
  rw [hr, ← foldLane_eq, ← foldLane_eq, hl₀, hm₀, hh₀', hl₁, hm₁, hh₁']
  simp only [hx, hy, hh₀, hh₁, zl₀, zm₀, zh₀, zl₁, zm₁, zh₁, BitVec.zero_xor]
  unfold foldLane
  rw [lane_mul, lane_mul, toPoly_xor, mul_data _ _ _ (small_gPower _ (small_toPoly h) 2) (pw_spec h 2 (by decide)),
    mul_data _ _ _ (small_gPower _ (small_toPoly h) 1) (pw_spec h 1 (by decide))]
  simpa only [tailInputs, List.map_cons, List.map_nil, sumPow_cons, sumPow_nil, List.length_cons,
    List.length_nil, Nat.reduceAdd, add_zero] using (sumPow_tailInputs (toPoly h) c [x, y] (by simp))

end rind.x86_64.aesgcmavx2asm

/-- info: 'rind.x86_64.aesgcmavx2asm.reduction_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.aesgcmavx2asm.reduction_run

/-- info: 'rind.x86_64.aesgcmavx2asm.mul_one_vec_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.aesgcmavx2asm.mul_one_vec_run
