module
public import RindIsa.AArch64
public import Rind.S2nGcm
public import Mathlib.Tactic.IntervalCases
@[expose] public section

open VG VG.AArch64 VG.VectorCrypto rind.vale rind.simd rind.s2n

/-!
# What the AES and GHASH vector instructions compute

VG's AArch64 model of the vector instructions that rind's AES and GHASH
assembly runs, at any key size, restated in the vocabulary of rind's AES-GCM
proofs: AESE and AESMC are FIPS 197's steps as Vale states them (`aese_eq`,
`aesMixColumns_eq`); PMULL is the carry-less product `clmul` (`polyMul_eq`);
EXT by eight bytes swaps the 64-bit halves `lo` and `hi` (`ext_swap`); and
REV64 is SP 800-38D's byte order with its halves swapped (`rev64b_eq`). SP
800-38D's GHASH by a table of the twisted key's powers is `reduceAll`
(`nistGhash_reduceAll`).
-/

set_option maxRecDepth 20000

namespace rind.aarch64.aesGcm

/-! ## Bytes -/

theorem getLsbD_ofVBytes (f : Nat → BitVec 8) (k : Nat) :
    (ofVBytes f).getLsbD k = (decide (k < 128) && (f (k / 8)).getLsbD (k % 8)) := by
  by_cases hk : k < 128
  · simp only [ofVBytes, BitVec.getLsbD_append]
    interval_cases k <;> simp
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp [hk]

theorem byte_ofVBytes (f : Nat → BitVec 8) {i : Nat} (hi : i < 16) : byte (ofVBytes f) i = f i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [byte, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, getLsbD_ofVBytes,
    show 8 * i + j < 128 by omega, show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega]

theorem ofVBytes_eq (f : Nat → BitVec 8) : ofVBytes f = ofBytes f :=
  eq_of_byte_eq fun i hi => by rw [byte_ofVBytes f hi, byte_ofBytes f hi]

theorem vbyte_eq (x : BitVec 128) (i : Nat) : vbyte x i = byte x i := rfl

/-! ## AES -/

/-- FIPS 197's S-box, checked on every byte. -/
def sboxAgrees (n : Nat) : Bool := aesSbox (BitVec.ofNat 8 n) == rind.vale.sboxTree (BitVec.ofNat 8 n)

theorem sboxAgrees_all : (List.range 256).all sboxAgrees = true := by decide +kernel

theorem aesSbox_eq (b : BitVec 8) : aesSbox b = sbox b := by
  rw [sbox_eq_tree]
  have h := List.all_eq_true.1 sboxAgrees_all b.toNat (List.mem_range.2 b.isLt)
  simpa [sboxAgrees, BitVec.ofNat_toNat] using h

theorem aesMul_one (b : BitVec 8) : aesMul 1 b = b := by
  simp [aesMul, List.range_succ, Nat.repeat]

theorem aesMul_two (b : BitVec 8) : aesMul 2 b = xtime b := by
  simp [aesMul, List.range_succ, Nat.repeat, aesXtimes, xtime]; rfl

theorem aesMul_three (b : BitVec 8) : aesMul 3 b = xtime b ^^^ b := by
  simp [aesMul, List.range_succ, Nat.repeat, aesXtimes, xtime, BitVec.xor_comm]; rfl

/-- AESE's substitution and shift are Vale's, in the other order, which
commutes as the S-box acts on each byte. -/
theorem aese_eq (x : BitVec 128) : aesMapBytes aesSbox (aesShiftRows x) = shiftRows (subBytes x) := by
  apply eq_of_byte_eq; intro i hi
  simp only [aesMapBytes, aesShiftRows, shiftRows, subBytes, ofVBytes_eq, byte_ofBytes _ hi, vbyte_eq,
    aesSbox_eq]
  rw [byte_ofBytes _ (by omega)]

theorem aesMixColumns_eq (x : BitVec 128) : aesMixColumns x = mixColumns x := by
  rw [mixColumns_eq]
  apply eq_of_byte_eq; intro i hi
  simp only [aesMixColumns, aesMixWith, rind.vale.fips197MixColumns, ofVBytes_eq, byte_ofBytes _ hi, vbyte_eq,
    aesMul_one, aesMul_two, aesMul_three]
  interval_cases i <;> simp only [Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd] <;> ac_rfl

/-! ## PMULL and the halves -/

theorem foldl_polyMul (a b : BitVec 64) : ∀ n,
    (List.range n).foldl (fun acc i => if a.getLsbD i then acc ^^^ (b.setWidth 128 <<< i) else acc) 0 =
      clmulAux b a n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, foldl_polyMul a b n, List.foldl_cons, List.foldl_nil, clmulAux]
    by_cases h : a.getLsbD n <;> simp [h]

theorem clmul_comm (a b : BitVec 64) : clmul a b = clmul b a :=
  toPoly_inj (by rw [toPoly_clmul, toPoly_clmul, mul_comm])

/-- PMULL's product is the carry-less product. -/
theorem polyMul_eq (a b : BitVec 64) : polyMul a b = clmul a b := by
  rw [polyMul, foldl_polyMul, clmul_comm]; unfold clmul; rfl

theorem karatsubaMid_eq (x : BitVec 128) : karatsubaMid x = lo x ^^^ hi x := rfl
theorem swap_zero : swap (0 : BitVec 128) = 0 := rfl

theorem vdword_zero (x : BitVec 128) : vdword x 0 = lo x := rfl
theorem vdword_one (x : BitVec 128) : vdword x 1 = hi x := rfl

theorem lo_swap (x : BitVec 128) : lo (swap x) = hi x := by simp [swap, lo_append]
theorem hi_swap (x : BitVec 128) : hi (swap x) = lo x := by simp [swap, hi_append]

theorem swap_xor (x y : BitVec 128) : swap (x ^^^ y) = swap x ^^^ swap y := by
  simp only [swap, lo_xor, hi_xor]
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_xor]
  split <;> rfl

theorem lo_setWidth (x : BitVec 64) : lo (x.setWidth 128) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [lo, hi', show i < 128 by omega]

/-- EXT of a register with itself by eight bytes swaps its halves. -/
theorem ext_swap (x : BitVec 128) : ((x ++ x) >>> 64).extractLsb' 0 128 = swap x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  rw [getLsbD_swap]
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, hi',
    decide_true, Bool.true_and, Nat.zero_add]
  by_cases h : i < 64
  · simp [show (i + 64) % 128 = i + 64 by omega, Nat.add_comm]
    intro; omega
  · simp [show ¬ 64 + i < 128 by omega, show (i + 64) % 128 = i - 64 by omega, show 64 + i - 128 = i - 64 by omega]

/-- REV64 on bytes is SP 800-38D's byte order with the halves swapped. -/
theorem rev64b_eq (x : BitVec 128) : VRevOp.rev64b.eval x = swap (reverseBytesQuad32 x) := by
  apply eq_of_byte_eq; intro i hi
  rw [VRevOp.eval, byte_ofVBytes _ hi, vbyte_eq]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [getLsbD_byte _ _ hj, getLsbD_byte _ _ hj, getLsbD_swap, getLsbD_reverseBytesQuad32 _ (by omega)]
  simp only [show 8 * i + j < 128 by omega, decide_true, Bool.true_and]
  congr 1
  interval_cases i <;> omega

/-- EXT by eight and REV64 turn the byte order of the tag around. -/
theorem rev64b_swap (x : BitVec 128) : VRevOp.rev64b.eval (swap x) = reverseBytesQuad32 x := by
  rw [rev64b_eq]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_swap, getLsbD_reverseBytesQuad32 _ (by omega), getLsbD_reverseBytesQuad32 _ hi, getLsbD_swap]
  simp only [hi, decide_true, Bool.true_and,
    show 8 * (15 - (i + 64) % 128 / 8) + (i + 64) % 128 % 8 < 128 by omega]
  congr 1; omega

/-! ## GHASH by a table of powers -/

/-- The blocks `xs`, each with the power of `H` its place in the hash takes,
as the kernels' table holds them: the last with `H` itself. -/
def pows (H : BitVec 128) : List (BitVec 128) → List (BitVec 128 × BitVec 128)
  | [] => []
  | y :: ys => (y, hPower (ghashTwist H) ys.length) :: pows H ys

theorem sum_pows (H : BitVec 128) : ∀ xs : List (BitVec 128),
    ((pows H xs).map fun p => toPoly (mulModel p.1 p.2)).sum = sumPow (toPoly H) (xs.map toPoly)
  | [] => by simp [pows, sumPow_nil]
  | y :: ys => by
    rw [pows, List.map_cons, List.sum_cons, sum_pows H ys, List.map_cons, sumPow_cons, List.length_map,
      mul_data _ _ _ (small_gPower _ (small_toPoly H) _) (toPoly_hPower H ys.length)]

/-- SP 800-38D's GHASH of the blocks `x :: xs` from `acc` is the products of
the first block plus the state, and of the rest, by the powers of the twisted
key the kernels' table holds, reduced once. -/
theorem nistGhash_reduceAll (H acc x : BitVec 128) (xs : List (BitVec 128)) :
    nistGhash H acc (x :: xs) = reduceAll (pows H ((x ^^^ acc) :: xs)) := by
  apply toPoly_inj
  rw [toPoly_nistGhash, ghashPoly_eq _ _ _ (by simp), toPoly_reduceAll, sum_pows, List.map_cons, sumPow_cons,
    List.map_cons, sumPow_cons, toPoly_xor, mulRev_add_left, List.length_cons, List.length_map]
  ring

/-- Writes to blocks that do not overlap commute. -/
theorem write_commute (m : Mem) (a b : Addr) (x y : BitVec 128)
    (h : ∀ i < 16, 16 ≤ (a + BitVec.ofNat 64 i - b).toNat) :
    (m.write a 16 x).write b 16 y = (m.write b 16 y).write a 16 x := by
  funext z
  by_cases ha : (z - a).toNat < 16
  · have hb := h _ ha
    rw [show a + BitVec.ofNat 64 (z - a).toNat = z by bv_omega] at hb
    simp only [Mem.write, ite_eq_left ha, ite_eq_right (Nat.not_lt.mpr hb)]
  · simp only [Mem.write, ite_eq_right ha]

end rind.aarch64.aesGcm
