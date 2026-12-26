module
public import Rind.Aes
public import Rind.AesSbox
public import Rind.GcmSpec
public import Rind.GhashSpec
public import VerifiedGarbage.TCB.X86_64.Avx512
@[expose] public section

/-!
# The x86_64 AES instruction model and Vale's AES rounds

VG and Vale lay out a state in memory order. Their S-boxes agree on all
256 bytes, their row shifts use the same indices, and VG's MixColumns'
products by 1, 2, and 3 give Vale's formula in terms of `xtime`.
The VEX and EVEX instructions use these same rounds on each lane.
-/

namespace rind.x86_64.vaes

open rind.vale

private theorem bytes_eq (f : Nat → BitVec 8) : VG.X86_64.ofBytes f = ofBytes f := by
  apply eq_of_byte_eq
  intro i hi
  rw [byte_ofBytes _ hi]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [getLsbD_byte _ _ hj]
  simp only [VG.X86_64.ofBytes, BitVec.getLsbD_append]
  interval_cases i <;> simp (disch := omega) only [Nat.reduceMul, ite_eq_left, ite_eq_right] <;> congr 1 <;> omega

set_option maxRecDepth 10000 in
private theorem sbox_table :
    (List.range 256).all (fun i => VG.X86_64.aesSbox (BitVec.ofNat 8 i) == sboxTree (BitVec.ofNat 8 i)) = true := by
  decide +kernel

private theorem sbox_agrees (b : BitVec 8) : VG.X86_64.aesSbox b = sbox b := by
  have hb := List.all_eq_true.mp sbox_table b.toNat (List.mem_range.mpr b.isLt)
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, beq_iff_eq, sbox_eq_tree] using hb

private theorem shift_agrees (x : BitVec 128) : VG.X86_64.aesShiftRows x = shiftRows x := by
  simp only [VG.X86_64.aesShiftRows, bytes_eq, shiftRows, VG.X86_64.byte, byte]

private theorem sub_agrees (x : BitVec 128) : VG.X86_64.aesMapBytes VG.X86_64.aesSbox x = subBytes x := by
  rw [VG.X86_64.aesMapBytes, bytes_eq, subBytes]
  congr 1
  funext i
  exact sbox_agrees _

private theorem mix_agrees (x : BitVec 128) : VG.X86_64.aesMixColumns x = mixColumns x := by
  have one (b : BitVec 8) : VG.X86_64.aesMul 0x01 b = b := by
    change 0#8 ^^^ b = b
    exact BitVec.zero_xor
  have two (b : BitVec 8) : VG.X86_64.aesMul 0x02 b = xtime b := by
    change 0#8 ^^^ xtime b = xtime b
    exact BitVec.zero_xor
  have three (b : BitVec 8) : VG.X86_64.aesMul 0x03 b = xtime b ^^^ b := by
    change (0#8 ^^^ b) ^^^ xtime b = _
    rw [BitVec.zero_xor, BitVec.xor_comm]
  rw [mixColumns_eq, fips197MixColumns, VG.X86_64.aesMixColumns, VG.X86_64.aesMixWith, bytes_eq]
  congr 1
  funext i
  simp only [one, two, three, VG.X86_64.byte, byte, BitVec.xor_assoc,
    Nat.mul_comm (i / 4) 4, Nat.add_comm (4 * (i / 4))]

/-- A middle AES round in the model used by VAES is Vale's AES round. -/
theorem aesenc_eq (x k : BitVec 128) :
    VG.X86_64.XBinOp.eval .aesenc x k = mixColumns (subBytes (shiftRows x)) ^^^ k := by
  rw [VG.X86_64.XBinOp.eval, mix_agrees, sub_agrees, shift_agrees]

/-- A final AES round in the model used by VAES is Vale's final AES round. -/
theorem aesenclast_eq (x k : BitVec 128) :
    VG.X86_64.XBinOp.eval .aesenclast x k = subBytes (shiftRows x) ^^^ k := by
  rw [VG.X86_64.XBinOp.eval, sub_agrees, shift_agrees]

private def inverseByte (n : Nat) : Bool :=
  let b := BitVec.ofNat 8 n
  VG.X86_64.aesInvSbox b == invAffine (sboxTree (invAffine b)) &&
    VG.X86_64.aesMul 0x0e b == gfMul b 0x0e && VG.X86_64.aesMul 0x0b b == gfMul b 0x0b &&
    VG.X86_64.aesMul 0x0d b == gfMul b 0x0d && VG.X86_64.aesMul 0x09 b == gfMul b 0x09

set_option maxRecDepth 16000 in
private theorem inverse_checked : (List.range 256).all inverseByte = true := by decide +kernel

private theorem inverse_byte (b : BitVec 8) :
    VG.X86_64.aesInvSbox b = invSbox b ∧ VG.X86_64.aesMul 0x0e b = gfMul b 0x0e ∧
    VG.X86_64.aesMul 0x0b b = gfMul b 0x0b ∧ VG.X86_64.aesMul 0x0d b = gfMul b 0x0d ∧
    VG.X86_64.aesMul 0x09 b = gfMul b 0x09 := by
  have h := List.all_eq_true.1 inverse_checked b.toNat (List.mem_range.2 b.isLt)
  simpa only [inverseByte, BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.and_eq_true, beq_iff_eq,
    invSbox_eq_invAffine, sbox_eq_tree, and_assoc] using h

private theorem unsub_agrees (x : BitVec 128) :
    VG.X86_64.aesMapBytes VG.X86_64.aesInvSbox (VG.X86_64.aesInvShiftRows x) = invSubBytes (invShiftRows x) := by
  simp only [VG.X86_64.aesMapBytes, VG.X86_64.aesInvShiftRows, invShiftRows, invSubBytes, bytes_eq,
    VG.X86_64.byte, byte, (inverse_byte _).1]

private theorem unmix_agrees (x : BitVec 128) : VG.X86_64.aesInvMixColumns x = invMixColumns x := by
  rw [invMixColumns_eq]
  simp only [VG.X86_64.aesInvMixColumns, VG.X86_64.aesMixWith, fips197InvMixColumns, bytes_eq,
    VG.X86_64.byte, byte, (inverse_byte _).2.1, (inverse_byte _).2.2.1, (inverse_byte _).2.2.2.1,
    (inverse_byte _).2.2.2.2, Nat.mul_comm 4, Nat.add_comm _ (_ * 4)]

/-- `AESDEC` is a round of FIPS 197's equivalent inverse cipher. -/
theorem aesdec_eq (x k : BitVec 128) : VG.X86_64.XBinOp.eval .aesdec x k = eqInvRound x k := by
  rw [VG.X86_64.XBinOp.eval, unmix_agrees, unsub_agrees, invSubBytes_invShiftRows, eqInvRound]

/-- `AESDECLAST` is that cipher's last round. -/
theorem aesdeclast_eq (x k : BitVec 128) :
    VG.X86_64.XBinOp.eval .aesdeclast x k = invSubBytes (invShiftRows x) ^^^ k := by
  rw [VG.X86_64.XBinOp.eval, unsub_agrees]

/-- `AESIMC` is InvMixColumns. -/
theorem aesimc_eq (x k : BitVec 128) : VG.X86_64.XBinOp.eval .aesimc x k = invMixColumns k := by
  rw [VG.X86_64.XBinOp.eval, unmix_agrees]

/-- The shuffle with the kernels' byte-swap mask reverses each lane's bytes. -/
theorem pshufb_bswap (x : BitVec 128) :
    VG.X86_64.XBinOp.eval .pshufb x 0x000102030405060708090a0b0c0d0e0f#128 = reverseBytesQuad32 x := by
  simp only [VG.X86_64.XBinOp.eval, bytes_eq]
  apply eq_of_byte_eq
  intro i hi
  rw [byte_ofBytes _ hi]
  rw [rind.vale.byte_reverseBytes x hi]
  interval_cases i <;> rfl

/-- Adding the lane's counter step wraps in its low word. -/
theorem paddd_inc32 (x : BitVec 128) (n : Nat) :
    VG.X86_64.XBinOp.eval .paddd x (0#96 ++ BitVec.ofNat 32 n) = inc32 x n := by
  unfold inc32
  generalize BitVec.ofNat 32 n = k
  have high (i : Nat) (hi : 32 ≤ i) : (0#96 ++ k).extractLsb' i 32 = 0#32 := by
    rw [BitVec.extractLsb'_append_eq_of_le hi, BitVec.extractLsb'_zero]
  simp only [VG.X86_64.XBinOp.eval, VG.X86_64.ofDwords, VG.X86_64.dword,
    Nat.reduceMul, high _ (by decide : 32 ≤ 32), high _ (by decide : 32 ≤ 64),
    high _ (by decide : 32 ≤ 96), BitVec.add_zero, BitVec.extractLsb'_append_eq_right]
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]

/-! ## A counter with the bytes of each half reversed

`swap` of the counter block's big-endian value is that register, and its
counter is a doubleword of it. -/

open rind.simd (lane32 ofLanes32)

theorem reverseBytes_swap (q : Quad32) : reverseBytesQuad32 (swap q) = swap (reverseBytesQuad32 q) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_reverseBytesQuad32 _ hk, getLsbD_swap, getLsbD_swap, getLsbD_reverseBytesQuad32 _ (by omega)]
  simp only [hk, decide_true, Bool.true_and, show 8 * (15 - k / 8) + k % 8 < 128 by omega]
  congr 1; omega

private theorem byte_swap (x : BitVec 128) {i : Nat} (hi : i < 16) : byte (swap x) i = byte x ((i + 8) % 16) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [getLsbD_byte _ _ hj, getLsbD_byte _ _ hj, getLsbD_swap, show (8 * i + j + 64) % 128 = 8 * ((i + 8) % 16) + j by omega,
    decide_eq_true (show 8 * i + j < 128 by omega), Bool.true_and]

/-- The shuffle that reverses the bytes of each half. -/
theorem pshufb_halves (x : BitVec 128) :
    VG.X86_64.XBinOp.eval .pshufb x 0x08090a0b0c0d0e0f0001020304050607#128 = swap (reverseBytesQuad32 x) := by
  simp only [VG.X86_64.XBinOp.eval, bytes_eq]
  apply eq_of_byte_eq
  intro i hi
  rw [byte_ofBytes _ hi, byte_swap _ hi, byte_reverseBytes _ (Nat.mod_lt _ (by decide))]
  interval_cases i <;> rfl

/-- It takes the register back to the counter block. -/
theorem pshufb_swap (q : Quad32) :
    VG.X86_64.XBinOp.eval .pshufb (swap q) 0x08090a0b0c0d0e0f0001020304050607#128 = reverseBytesQuad32 q := by
  rw [pshufb_halves, reverseBytes_swap, swap_swap]

/-- Adding one to that doubleword counts the block up, modulo 2³². -/
theorem paddd_swap (q : Quad32) :
    VG.X86_64.XBinOp.eval .paddd (swap q) 0x10000000000000000#128 = swap (inc32 q 1) := by
  change ofLanes32 (fun i => lane32 (swap q) i + lane32 0x10000000000000000#128 i) = _
  refine Eq.trans ?_ (ofLanes32_lane32 _)
  apply ofLanes32_ext
  intro i hi
  have c0 : lane32 0x10000000000000000#128 0 = 0#32 := by decide
  have c1 : lane32 0x10000000000000000#128 1 = 0#32 := by decide
  have c2 : lane32 0x10000000000000000#128 2 = 1#32 := by decide
  have c3 : lane32 0x10000000000000000#128 3 = 0#32 := by decide
  rw [lane32_swap _ hi, lane32_swap _ hi]
  interval_cases i
  · rw [c0, BitVec.add_zero]; exact (lane32_inc32 q 1 (by omega) (by omega)).symm
  · rw [c1, BitVec.add_zero]; exact (lane32_inc32 q 1 (by omega) (by omega)).symm
  · rw [c2, show (2 + 2) % 4 = 0 by rfl, lane32_inc32_zero]
  · rw [c3, BitVec.add_zero]; exact (lane32_inc32 q 1 (by omega) (by omega)).symm

end rind.x86_64.vaes

/-- info: 'rind.x86_64.vaes.aesenc_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.vaes.aesenc_eq

/-- info: 'rind.x86_64.vaes.aesenclast_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.vaes.aesenclast_eq
