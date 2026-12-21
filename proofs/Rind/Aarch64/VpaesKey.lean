module
public import Rind.Aarch64.VpaesBlock
@[expose] public section

/-! The schedule writes the same FIPS key order in opposite directions.
For decryption the running ShiftRows index is the destination slot
modulo four. For encryption it is the negative of that slot. -/

open VG VG.AArch64 Rind.AArch64.Vpaes rind.aarch64.asm rind.vale
open rind.aarch64.gcm8x192 (byte_ofVBytes)

namespace rind.aarch64.vpaes

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def slot (dec : Bool) (alg : Algorithm) (i : Nat) := if dec then nr alg - i else i

def shiftRow (dec : Bool) (alg : Algorithm) (i : Nat) :=
  if dec then 8 + slot dec alg i % 4 else order i

theorem nr_bounds (a : Algorithm) : 10 ≤ nr a ∧ nr a ≤ 14 ∧ nr a % 2 = 0 := by
  cases a <;> decide

theorem shift_bounds (d : Bool) (a : Algorithm) (i : Nat) :
    8 ≤ shiftRow d a i ∧ shiftRow d a i < 12 := by
  unfold shiftRow order
  split <;> omega

/-- Adding 48 then clearing bit six steps backwards through the four
permutations. The base address has its low seven bits clear. -/
theorem shift_next (a : Addr) (ha : a.toNat % 128 = 0) (d : Bool) (alg : Algorithm)
    (i : Nat) (hi : i < nr alg) :
    (rowAddr a (shiftRow d alg i) + 48) &&& Rind.AArch64.bitMask 63 57 =
      rowAddr a (shiftRow d alg (i+1)) := by
  let high := BitVec.ofNat 57 (a.toNat / 128 + 1)
  have addr (j : Nat) (hj : j < 8) : rowAddr a (8+j) = high ++ BitVec.ofNat 7 (16*j) := by
    apply BitVec.eq_of_toNat_eq
    simp only [rowAddr, high, BitVec.toNat_add, BitVec.toNat_append_eq_mul_add, BitVec.toNat_ofNat]
    omega
  let k := shiftRow d alg i - 8
  have hk : k < 4 := by have := shift_bounds d alg i; unfold k; omega
  have eq : shiftRow d alg (i+1) = 8 + (k+3)%4 := by
    cases d <;> simp only [k, shiftRow, slot, order, Bool.false_eq_true, ↓reduceIte] <;> omega
  have add : rowAddr a (shiftRow d alg i) + 48 = rowAddr a (8+(k+3)) := by
    have h := shift_bounds d alg i
    unfold rowAddr k
    bv_omega
  rw [add, eq, addr _ (by omega), addr _ (by omega),
    show Rind.AArch64.bitMask 63 57 = BitVec.allOnes 57 ++ (63#7) by decide,
    BitVec.and_append, BitVec.and_allOnes]
  generalize k = j at *
  interval_cases j <;> rfl

def storedKey (d : Bool) (alg : Algorithm) (kw : List (BitVec 32)) (i : Nat) :=
  expanded d alg (keyToRoundKeys alg kw) (slot d alg i)

theorem round_lookup (alg : Algorithm) (kw : List (BitVec 32)) (i : Nat) (hi : i ≤ nr alg) :
    (keyToRoundKeys alg kw)[i]! = roundKey alg kw i := by
  rw [keyToRoundKeys_eq]
  rw [getElem!_pos _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

theorem inverse_lookup (alg : Algorithm) (kw : List (BitVec 32)) (i : Nat) (hi : i ≤ nr alg) :
    (eqInvRoundKeys alg (keyToRoundKeys alg kw))[i]! =
      if i = 0 ∨ i = nr alg then roundKey alg kw i else invMixColumns (roundKey alg kw i) := by
  rw [getElem!_pos _ _ (by simp [eqInvRoundKeys, hi])]
  simp only [eqInvRoundKeys, List.getElem_map, List.getElem_range, round_lookup alg kw i hi]

def mangle (d : Bool) (x : Quad32) := if d then mangleDec x else mix3 (x ^^^ splat 0x5b)

theorem mangle_correct (d : Bool) (alg : Algorithm) (kw : List (BitVec 32)) (i : Nat)
    (hi : 0 < i) (hn : i < nr alg) :
    perm (shiftRow d alg i) (mangle d (encode (roundKey alg kw i))) = storedKey d alg kw i := by
  cases d
  · have s : mix3 (splat 0x5b) = splat 0x5b := by simp [mix3, rot_splat]
    simp only [storedKey, expanded, slot, shiftRow, mangle, Bool.false_eq_true, ↓reduceIte, encKey,
      show i ≠ 0 by omega, show i ≤ nr alg - 1 by omega, round_lookup alg kw i hn.le, mix3_xor, s,
      mix3_encode, middleKey, phase]
  · simp only [storedKey, expanded, slot, shiftRow, mangle, ↓reduceIte, decKey,
      show nr alg - i ≠ 0 by omega, show nr alg - i ≤ nr alg - 1 by omega,
      show nr alg - 1 + 1 - (nr alg - i) = i by omega, inverse_lookup alg kw i hn.le,
      show i ≠ 0 by omega, show i ≠ nr alg by omega, or_self, mangleDec_correct, dState, dPhase_eq]

theorem first_correct (d : Bool) (alg : Algorithm) (kw : List (BitVec 32)) :
    (if d then perm (shiftRow d alg 0) (roundKey alg kw 0) else encode (roundKey alg kw 0)) =
      storedKey d alg kw 0 := by
  have h := nr_bounds alg
  cases d <;> simp only [storedKey, expanded, slot, shiftRow, Bool.false_eq_true, ↓reduceIte,
    Nat.sub_zero, encKey, decKey, show nr alg ≠ 0 by omega, show ¬nr alg ≤ nr alg - 1 by omega,
    round_lookup alg kw 0 (by omega), inverse_lookup alg kw 0 (by omega), true_or, dPhase_eq]

theorem last_correct (d : Bool) (alg : Algorithm) (kw : List (BitVec 32)) :
    let k := roundKey alg kw (nr alg)
    let x := if d then encode k else perm (shiftRow d alg (nr alg)) (encode k)
    transformRows (if d then 45 else 43) (x ^^^ splat 0x5b) = storedKey d alg kw (nr alg) := by
  have hn := nr_bounds alg
  have endrow : shiftRow false alg (nr alg) = 8 + nr alg % 4 := by cases alg <;> decide
  have inverse (x : Quad32) : transformRows 43 (encode x ^^^ splat 0x5b) = x ^^^ splat 0x63 := by
    have off : encode (splat 0x63) = splat 0x5b := by decide +kernel
    rw [← off, ← encode_xor]
    apply eq_of_byte_eq
    intro i hi
    simp only [transformRows, encode, tbl, byte_ofVBytes _ hi, upper, byte_and, byte_xor, splat]
    exact (byte_correct _).2.2
  cases d
  · simp only [Bool.false_eq_true, ↓reduceIte, endrow, storedKey, slot, expanded, encKey,
      show nr alg ≠ 0 by omega, show ¬nr alg ≤ nr alg - 1 by omega, round_lookup alg kw _ (le_refl _),
      perm_encode (show 8 + nr alg % 4 < 12 by omega), inverse, finalKey, perm_xor,
      perm_splat (show 8 + nr alg % 4 < 12 by omega)]
  · simp only [↓reduceIte, storedKey, slot, expanded, decKey, Nat.sub_self,
      show nr alg - 1 + 1 = nr alg by omega, inverse_lookup alg kw _ (le_refl _), or_true]
    exact (keyRows_correct _).2.2.2.2

end rind.aarch64.vpaes

/-- info: 'rind.aarch64.vpaes.shift_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.shift_next

/-- info: 'rind.aarch64.vpaes.first_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.first_correct

/-- info: 'rind.aarch64.vpaes.mangle_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.mangle_correct

/-- info: 'rind.aarch64.vpaes.last_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.last_correct
