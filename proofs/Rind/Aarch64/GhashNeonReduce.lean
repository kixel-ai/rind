module
public import Rind.Aarch64.AesGcm8x192Ops
@[expose] public section

open VG.AArch64 rind.simd rind.vale rind.s2n

namespace rind.aarch64.ghashNeon

/-! The two Montgomery folds by 0xc200000000000000 run in parallel.
Only the low half of the first fold feeds the second, and it is shifted
out entirely by the second fold's left shifts. -/

def lower (x : BitVec 64) := x <<< 57 ^^^ x <<< 62 ^^^ x <<< 63
def upper (x : BitVec 64) := x >>> 7 ^^^ x >>> 2 ^^^ x >>> 1

private theorem times_c (x : BitVec 64) : clmul c64 x =
    x.setWidth 128 <<< 57 ^^^ x.setWidth 128 <<< 62 ^^^ x.setWidth 128 <<< 63 := by
  apply toPoly_inj
  rw [toPoly_clmul, toPoly_c64, toPoly_xor, toPoly_xor, toPoly_shift x 57 (by decide),
    toPoly_shift x 62 (by decide), toPoly_shift x 63 (by decide)]
  ring

private theorem lower_c (x : BitVec 64) : lo (clmul c64 x) = lower x := by
  rw [times_c]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lo, lower, BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, Nat.zero_add, hi, decide_true, Bool.true_and]
  simp (disch := omega) only [decide_eq_true (show i < 128 by omega), Bool.true_and,
    show i - 57 < 128 by omega, show i - 62 < 128 by omega, show i - 63 < 128 by omega, decide_true]

private theorem upper_c (x : BitVec 64) : hi (clmul c64 x) = upper x := by
  rw [times_c]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [rind.vale.hi, upper, BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  simp [show 64 + i < 128 by omega, show ¬ 64 + i < 57 by omega, show ¬ 64 + i < 62 by omega,
    show ¬ 64 + i < 63 by omega, show 64 + i - 57 = 7 + i by omega, show 64 + i - 62 = 2 + i by omega,
    show 64 + i - 63 = 1 + i by omega, show 7 + i < 128 by omega, show 2 + i < 128 by omega,
    show 1 + i < 128 by omega]

private theorem lower_add (x y : BitVec 64) : lower (x ^^^ lower y) = lower x := by
  simp (config := { decide := true }) only [lower, BitVec.shiftLeft_xor_distrib, ← BitVec.shiftLeft_add,
    BitVec.shiftLeft_eq_zero, BitVec.xor_zero]

private theorem halves {x y : BitVec 128} (l : lo x = lo y) (h : hi x = hi y) : x = y := by
  apply toPoly_inj
  rw [toPoly_halves x, toPoly_halves y, l, h]

/-- The reduced product, given the low, middle and high Karatsuba terms.
The two lanes of v0 hold the two low words being folded. -/
def reduce (l m h : BitVec 128) :=
  let mid := m ^^^ l ^^^ h ^^^ (lo h ++ hi l)
  let a := lo l
  let b := lo mid ^^^ lower a
  (hi h ^^^ b ^^^ upper b) ++ (hi mid ^^^ lower (lo mid) ^^^ a ^^^ upper a)

private theorem mid_lo (a l h : BitVec 128) :
    lo (a ^^^ (lo h ++ hi l)) = lo a ^^^ hi l := by
  exact (lo_xor a (lo h ++ hi l)).trans (congrArg (fun x => lo a ^^^ x) (lo_append _ _))

private theorem mid_hi (a l h : BitVec 128) :
    hi (a ^^^ (lo h ++ hi l)) = hi a ^^^ lo h := by
  exact (hi_xor a (lo h ++ hi l)).trans (congrArg (fun x => hi a ^^^ x) (hi_append _ _))

set_option maxHeartbeats 1000000 in
theorem reduce_eq (l m h : BitVec 128) : reduce l m h = reduceModel l m h := by
  apply halves
  · simp only [reduce, reduceModel, swap, mid_lo, mid_hi, lo_xor, hi_xor, lo_append,
      lower_c, upper_c, lower_add]
    ac_rfl
  · simp only [reduce, reduceModel, swap, mid_lo, mid_hi, lo_xor, hi_xor, hi_append, lower_c, upper_c]

private theorem ext8 (x y : BitVec 128) :
    ((y ++ x) >>> 64).extractLsb' 0 128 = lo y ++ hi x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
    lo, hi, hi', decide_true, Bool.true_and, Nat.zero_add]
  by_cases h : i < 64
  · simp [h, show 64 + i < 128 by omega]
  · simp [h, show ¬ 64 + i < 128 by omega, show i - 64 < 64 by omega,
      show 64 + i - 128 = i - 64 by omega]

theorem insert0 (x : BitVec 128) (y : BitVec 64) : setLane x 64 0 y = hi x ++ y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [setLane, hi, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth]
  interval_cases i <;> simp (config := { decide := true })

theorem insert1 (x : BitVec 128) (y : BitVec 64) : setLane x 64 1 y = y ++ lo x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [setLane, lo, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth]
  interval_cases i <;> simp (config := { decide := true })

def shl (x : BitVec 128) (n : Nat) := VArr.d2.map2 (fun _ _ b => b <<< n) 0 x
def shr (x : BitVec 128) (n : Nat) := VArr.d2.map2 (fun _ _ b => b >>> n) 0 x

/-- The register expression left by the instructions after the third product. -/
def finish (l m h : BitVec 128) :=
  let mid := m ^^^ l ^^^ h ^^^ ((h ++ l) >>> 64).extractLsb' 0 128
  let a := setLane l 64 1 (lo mid)
  let b := shl a 62 ^^^ shl a 57 ^^^ shl a 63 ^^^ mid
  let c := setLane a 64 1 (lo b)
  let d := setLane h 64 0 (hi b)
  shr (c ^^^ shr c 1) 1 ^^^ (d ^^^ c) ^^^ shr (shr c 1) 6

private theorem shl3 (x y : BitVec 64) :
    x <<< 62 ^^^ x <<< 57 ^^^ x <<< 63 ^^^ y = y ^^^ lower x := by
  rw [BitVec.xor_comm _ y, BitVec.xor_comm (x <<< 62) (x <<< 57)]
  rfl

private theorem shr3 (x y : BitVec 64) :
    (x ^^^ x >>> 1) >>> 1 ^^^ (y ^^^ x) ^^^ (x >>> 1) >>> 6 = y ^^^ x ^^^ upper x := by
  simp only [upper, BitVec.ushiftRight_xor_distrib, ← BitVec.shiftRight_add, Nat.reduceAdd]
  ac_rfl

theorem finish_eq (l m h : BitVec 128) : finish l m h = reduceModel l m h := by
  rw [← reduce_eq]
  apply halves <;>
    simp only [finish, ext8, insert1, insert0, shl, shr, VArr.map2, ofVDwords, gcm8x192.vdword_zero,
      gcm8x192.vdword_one, lo_append, hi_append, mid_lo, mid_hi, lo_xor, hi_xor, shl3, shr3, reduce]

end rind.aarch64.ghashNeon
