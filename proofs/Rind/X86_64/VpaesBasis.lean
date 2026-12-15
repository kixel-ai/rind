module
public import Rind.X86_64.VpaesHelpers
public import Rind.Aes
import Rind.AesSbox
import VerifiedGarbage.Proof.Gcm.X86_64.Rev
import Std.Tactic.BVDecide
@[expose] public section

/-!
# The composite-field basis of vpaes

The input tables change basis linearly, so the round keys can be expanded
in that basis. The two inversion tables feed three pairs of output tables.
Each pair omits the constant term of the AES affine map. The schedule adds
it back with row 24, while the cipher absorbs it into the stored keys.
-/

namespace Rind.X86_64.Vpaes
open VG.X86_64 hiding byte ofBytes
open rind.vale

/-- PSHUFB on one byte, including the zero output for a set top bit. -/
def selectByte (t : Nat) (c : BitVec 8) : BitVec 8 :=
  if c.msb then 0 else byte (row t) (c.extractLsb' 0 4).toNat

/-- Change basis with two adjacent rows. -/
def changeByte (t : Nat) (b : BitVec 8) : BitVec 8 :=
  selectByte (t + 1) (b >>> 4) ^^^ selectByte t (b &&& 15)

/-- Encode a block in the basis used for forward rounds and key expansion. -/
def encode (v : Quad32) : Quad32 := ofBytes fun i => changeByte 3 (byte v i)

theorem byte_encode (v : Quad32) {i : Nat} (hi : i < 16) :
    byte (encode v) i = changeByte 3 (byte v i) := byte_ofBytes _ hi

private def LinearRow (t : Nat) : Prop :=
  ∀ a b : BitVec 4, selectByte t ((a ^^^ b).setWidth 8) =
    selectByte t (a.setWidth 8) ^^^ selectByte t (b.setWidth 8)

private theorem linear_pair (t : Nat) (lo : LinearRow t) (hi : LinearRow (t + 1)) (x y : BitVec 8) :
    changeByte t (x ^^^ y) = changeByte t x ^^^ changeByte t y := by
  unfold LinearRow at lo hi
  have hl (v : BitVec 8) : v &&& 15 = (v.extractLsb' 0 4).setWidth 8 := by bv_decide
  have hh (v : BitVec 8) : v >>> 4 = (v.extractLsb' 4 4).setWidth 8 := by bv_decide
  simp only [changeByte, hl, hh, BitVec.extractLsb'_xor, lo, hi]
  ac_rfl

theorem linear (x y : BitVec 8) :
    changeByte 3 (x ^^^ y) = changeByte 3 x ^^^ changeByte 3 y :=
  linear_pair 3 (by unfold LinearRow; decide +kernel) (by unfold LinearRow; decide +kernel) x y

theorem inverse_linear (x y : BitVec 8) :
    changeByte 37 (x ^^^ y) = changeByte 37 x ^^^ changeByte 37 y :=
  linear_pair 37 (by unfold LinearRow; decide +kernel) (by unfold LinearRow; decide +kernel) x y

theorem encode_xor (v w : Quad32) : encode (v ^^^ w) = encode v ^^^ encode w := by
  apply eq_of_byte_eq
  intro i hi
  rw [byte_encode _ hi, byte_xor, linear, byte_xor, byte_encode _ hi, byte_encode _ hi]

theorem encode_shift (v : Quad32) (n : Nat) (hn : n % 8 = 0) :
    encode (v <<< n) = encode v <<< n := by
  apply eq_of_byte_eq
  intro i hi
  rw [byte_encode _ hi, byte_shl _ n hn hi, byte_shl _ n hn hi]
  split
  · rfl
  · rw [byte_encode _ (by omega)]

theorem encode_prefix (v : Quad32) : encode (xorPrefix v) = xorPrefix (encode v) := by
  simp only [xorPrefix, encode_xor, encode_shift _ 32 (by decide), encode_shift _ 64 (by decide)]

private theorem byte_lookup (t : Nat) (v : Quad32) {i : Nat} (hi : i < 16) :
    byte (lookup (row t) v) i = selectByte t (byte v i &&& 15) := by
  have hm (a : BitVec 8) : (a &&& 15).msb = false := by bv_decide
  have hl (a : BitVec 8) : (a &&& 15).extractLsb' 0 4 = a.extractLsb' 0 4 := by bv_decide
  unfold selectByte
  simp only [hm, Bool.false_eq_true, ite_false, hl]
  exact VG.Proof.Gcm.X86_64.byte_ofBytes _ hi

private theorem byte_high (v : Quad32) (i : Nat) :
    byte (v >>> 4) i &&& (15 : BitVec 8) = byte v i >>> 4 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  interval_cases k <;> simp [byte] <;> congr 1 <;> omega

theorem transform_byte (t : Nat) (v : Quad32) {i : Nat} (hi : i < 16) :
    byte (lookup (row (t + 1)) (v >>> 4) ^^^ lookup (row t) v) i = changeByte t (byte v i) := by
  rw [byte_xor, byte_lookup _ _ hi, byte_lookup _ _ hi, byte_high]
  rfl

theorem transform_encode (v : Quad32) :
    lookup (row 4) (v >>> 4) ^^^ lookup (row 3) v = encode v := by
  apply eq_of_byte_eq
  intro i hi
  exact transform_byte 3 v hi |>.trans (byte_encode _ hi).symm

/-- PSHUFB of one row by all sixteen bytes. -/
def selectRow (t : Nat) (v : Quad32) : Quad32 := XBinOp.eval .pshufb (row t) v

theorem byte_selectRow (t : Nat) (v : Quad32) {i : Nat} (hi : i < 16) :
    byte (selectRow t v) i = selectByte t (byte v i) := by
  unfold selectRow XBinOp.eval
  exact VG.Proof.Gcm.X86_64.byte_ofBytes _ hi

/-- XMM2 and XMM3 at the end of the common inversion circuit. -/
def indices (v : Quad32) : Quad32 × Quad32 :=
  let l := v &&& row 2
  let h := (v >>> 4) &&& row 2
  let d := selectRow 1 l
  (selectRow 0 (selectRow 0 h ^^^ d) ^^^ (l ^^^ h),
   selectRow 0 (selectRow 0 (l ^^^ h) ^^^ d) ^^^ h)

/-- One pair of output tables applied to the inversion results. -/
def substitute (t : Nat) (v : Quad32) : Quad32 :=
  selectRow (t + 1) (indices v).2 ^^^ selectRow t (indices v).1

def substituteByte (t : Nat) (v : BitVec 8) : BitVec 8 :=
  let l := v &&& 15
  let h := v >>> 4
  let d := selectByte 1 l
  selectByte (t + 1) (selectByte 0 (selectByte 0 (l ^^^ h) ^^^ d) ^^^ h) ^^^
    selectByte t (selectByte 0 (selectByte 0 h ^^^ d) ^^^ (l ^^^ h))

theorem byte_mask (v : Quad32) {i : Nat} (hi : i < 16) :
    byte (v &&& row 2) i = byte v i &&& 15 := by
  have h : ∀ j : Fin 16, byte (row 2) j.val = 15 := by decide +kernel
  rw [← h ⟨i, hi⟩]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [byte, hk]

theorem byte_substitute (t : Nat) (v : Quad32) {i : Nat} (hi : i < 16) :
    byte (substitute t v) i = substituteByte t (byte v i) := by
  simp only [substitute, indices, byte_xor, byte_selectRow _ _ hi, byte_mask _ hi, byte_high,
    substituteByte]

/-- Rows 5 and 6 implement the S-box without its affine constant. -/
theorem substitute_encode (v : Quad32) : substitute 5 (encode v) = encode (subBytes v) ^^^ row 24 := by
  have h : ∀ b : BitVec 8, substituteByte 5 (changeByte 3 b) =
      changeByte 3 (sboxTree b) ^^^ 0x5b := by decide +kernel
  have c : ∀ j : Fin 16, byte (row 24) j.val = 0x5b := by decide +kernel
  apply eq_of_byte_eq
  intro i hi
  rw [byte_substitute _ _ hi, byte_encode _ hi, h, byte_xor, byte_encode _ hi,
    byte_subBytes _ hi, sbox_eq_tree, show byte (row 24) i = 0x5b from c ⟨i, hi⟩]

/-- The output transform undoes the input transform. -/
theorem transform_decode (v : Quad32) :
    lookup (row 26) (encode v >>> 4) ^^^ lookup (row 25) (encode v) = v := by
  have h : ∀ b : BitVec 8, changeByte 25 (changeByte 3 b) = b := by decide +kernel
  apply eq_of_byte_eq
  intro i hi
  rw [transform_byte 25 _ hi, byte_encode _ hi, h]

/-- Rows 7 and 8 supply twice the linear part for MixColumns. -/
theorem substitute_double (v : Quad32) {i : Nat} (hi : i < 16) :
    byte (substitute 7 (encode v)) i = changeByte 3 (xtime (sbox (byte v i) ^^^ 0x63)) := by
  have h : ∀ b : BitVec 8, substituteByte 7 (changeByte 3 b) =
      changeByte 3 (xtime (sboxTree b ^^^ 0x63)) := by decide +kernel
  rw [byte_substitute _ _ hi, byte_encode _ hi, h, sbox_eq_tree]

/-- Rows 9 and 10 return the unencoded last-round substitution. -/
theorem substitute_last (v : Quad32) {i : Nat} (hi : i < 16) :
    byte (substitute 9 (encode v)) i = sbox (byte v i) ^^^ 0x63 := by
  have h : ∀ b : BitVec 8, substituteByte 9 (changeByte 3 b) =
      sboxTree b ^^^ 0x63 := by decide +kernel
  rw [byte_substitute _ _ hi, byte_encode _ hi, h, sbox_eq_tree]

/-- Decryption undoes the affine part before inversion. The input
operands include the offset that the decryption keys supply. -/
def inverseBasis (v : Quad32) : Quad32 :=
  ofBytes fun i => changeByte 37 (byte v i ^^^ 0x63)

theorem byte_inverseBasis (v : Quad32) {i : Nat} (hi : i < 16) :
    byte (inverseBasis v) i = changeByte 37 (byte v i ^^^ 0x63) := byte_ofBytes _ hi

theorem transform_inverse (v : Quad32) :
    let u := encode v ^^^ row 24
    lookup (row 28) (u >>> 4) ^^^ lookup (row 27) u = inverseBasis v := by
  have h : ∀ b : BitVec 8, changeByte 27 (changeByte 3 b ^^^ 0x5b) =
      changeByte 37 (b ^^^ 0x63) := by decide +kernel
  have c : ∀ j : Fin 16, byte (row 24) j.val = 0x5b := by decide +kernel
  apply eq_of_byte_eq
  intro i hi
  rw [transform_byte 27 _ hi, byte_xor, byte_encode _ hi,
    show byte (row 24) i = 0x5b from c ⟨i, hi⟩, h, byte_inverseBasis _ hi]

/-- The four inverse output pairs compute the coefficients of the
inverse MixColumns matrix. The fifth pair returns plain bytes. -/
theorem inverse_substitute (v : Quad32) {i : Nat} (hi : i < 16) :
    let b := invSbox (byte v i)
    byte (substitute 39 (inverseBasis v)) i = changeByte 37 (gfMul b 9) ∧
    byte (substitute 41 (inverseBasis v)) i = changeByte 37 (gfMul b 13) ∧
    byte (substitute 43 (inverseBasis v)) i = changeByte 37 (gfMul b 11) ∧
    byte (substitute 45 (inverseBasis v)) i = changeByte 37 (gfMul b 14) ∧
    byte (substitute 47 (inverseBasis v)) i = b := by
  simp only [byte_substitute _ _ hi, byte_inverseBasis _ hi, invSbox_eq_invAffine, sbox_eq_tree]
  generalize byte v i = x
  revert x
  decide +kernel

end Rind.X86_64.Vpaes
