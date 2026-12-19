module
public import Rind.Aarch64.VpaesStack
@[expose] public section

/-! CTR increments the big-endian low word modulo 2³². The assembly
holds this word in host byte order in w6 and replaces lane three of
each counter with the result of REV. -/

open VG VG.AArch64 Rind.AArch64.Vpaes rind.aarch64.asm rind.vale

namespace rind.aarch64.vpaes

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def counter (iv : Quad32) (i : Nat) := reverseBytesQuad32 (inc32 (reverseBytesQuad32 iv) i)
def countWord (iv : Quad32) (i : Nat) := (reverseBytesQuad32 iv).extractLsb' 0 32 + BitVec.ofNat 32 i

theorem rev32_bits (w : BitVec 32) (i : Nat) (hi : i < 32) :
    (rev32 w).getLsbD i = w.getLsbD (8 * (3 - i / 8) + i % 8) := by
  change @BitVec.getLsbD (8+8+8+8)
    (w.extractLsb' 0 8 ++ w.extractLsb' 8 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 24 8) i = _
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split <;> rename_i h
  · simp only [h, decide_true, Bool.true_and]; congr 1; omega
  split <;> rename_i g
  · simp only [g, decide_true, Bool.true_and]; congr 1; omega
  split <;> rename_i f
  · simp only [f, decide_true, Bool.true_and]; congr 1; omega
  · simp only [show i-8-8-8 < 8 by omega, decide_true, Bool.true_and]; congr 1; omega

theorem inc_bits (v : Quad32) (i k : Nat) :
    (inc32 v i).getLsbD k = if k < 32 then (v.extractLsb' 0 32 + BitVec.ofNat 32 i).getLsbD k
    else (v.extractLsb' 32 96).getLsbD (k-32) := by
  exact BitVec.getLsbD_append (x := v.extractLsb' 32 96) (y := v.extractLsb' 0 32 + BitVec.ofNat 32 i)

theorem counter_zero (iv : Quad32) : counter iv 0 = iv := by
  have e (x : Quad32) : inc32 x 0 = x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [inc_bits]
    by_cases h : i < 32
    · simp [h]
    · simp only [h, ↓reduceIte, BitVec.getLsbD_extractLsb', show i-32 < 96 by omega, decide_true, Bool.true_and,
        show 32+(i-32) = i by omega]
  rw [counter, e, reverseBytesQuad32_involutive]

theorem count_word (iv : Quad32) : rev32 (iv.extractLsb' 96 32) = countWord iv 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [rev32_bits _ i hi, countWord, show BitVec.ofNat 32 0 = 0#32 by rfl, BitVec.add_zero,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', getLsbD_reverseBytesQuad32 _ (by omega)]
  simp only [decide_eq_true hi, decide_eq_true (show 8 * (3 - i/8) + i%8 < 32 by omega), Bool.true_and]
  congr 1; omega

theorem set_counter (iv : Quad32) (i j : Nat) :
    setLane (counter iv i) 32 3 (rev32 (countWord iv j)) = counter iv j := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [setLane, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
    Nat.reduceMul, hk, decide_true, Bool.true_and, counter, getLsbD_reverseBytesQuad32 _ hk]
  by_cases h : k < 96
  · have lo : ¬8 * (15 - k / 8) + k % 8 < 32 := by omega
    simp only [h, inc_bits, lo, ↓reduceIte]; simp
  · have lo : 8 * (15 - k / 8) + k % 8 < 32 := by omega
    have hw : k - 96 < 32 := by omega
    simp only [h, hw, show k-96 < 128 by omega, inc_bits, lo, ↓reduceIte,
      decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.not_true, Bool.and_false, Bool.false_or,
      rev32_bits _ _ hw, countWord, show 8 * (3 - (k-96)/8) + (k-96)%8 = 8 * (15 - k/8) + k%8 by omega]

theorem count_add (iv : Quad32) (i j : Nat) :
    countWord iv i + BitVec.ofNat 32 j = countWord iv (i+j) := by
  rw [countWord,countWord,BitVec.ofNat_add,BitVec.add_assoc]

theorem read_last_word (m : Mem) (a : Addr) : m.read (a+12) 4 = (m.read a 16).extractLsb' 96 32 := by
  apply Mem.read_eq_of_bytes
  intro i hi
  rw [show a+12+BitVec.ofNat 64 i = a+BitVec.ofNat 64 (12+i) by bv_omega,
    ← Mem.extractLsb'_read m a (n := 16) (j := 12+i) (by omega)]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_extractLsb', hj, show 8*i+j < 32 by omega, decide_true, Bool.true_and]
  congr 1; omega

end rind.aarch64.vpaes

/-- info: 'rind.aarch64.vpaes.set_counter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.set_counter

/-- info: 'rind.aarch64.vpaes.read_last_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.read_last_word
