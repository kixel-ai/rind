module
public import Rind.X86_64.VpaesKeys
import Std.Tactic.BVDecide
@[expose] public section

/-!
# The rotating layout of the vpaes cipher cores

In a middle round the data and key are in the same ShiftRows layout.
The two MixColumns shuffles compensate for this layout. Moving the
layout through the round exposes an ordinary FIPS 197 column, and
leaves one more implicit ShiftRows for the next round.
-/

namespace Rind.X86_64.Vpaes
open VG.X86_64 hiding byte ofBytes
open rind.vale

/-- The inverse ShiftRows power, reduced modulo four. -/
def opposite (j : Nat) := (4 - j) % 4

theorem opposite_lt (j : Nat) : opposite j < 4 := Nat.mod_lt _ (by decide)

private def pos (j i : Nat) := i % 4 + 4 * ((i / 4 + j * (i % 4)) % 4)

private theorem pos_lt (j i : Nat) : pos j i < 16 := by unfold pos; omega

private theorem permute_at (v : Quad32) {j i : Nat} (hj : j < 4) (hi : i < 16) :
    byte (permute j v) i = byte v (pos j i) := byte_permute v hj hi

theorem permute_zero (v : Quad32) : permute 0 v = v := by
  apply eq_of_byte_eq
  intro i hi
  rw [byte_permute _ (by decide) hi]
  congr 1
  simp
  omega

theorem permute_xor {j : Nat} (hj : j < 4) (v w : Quad32) :
    permute j (v ^^^ w) = permute j v ^^^ permute j w := by
  apply eq_of_byte_eq
  intro i hi
  rw [byte_xor, byte_permute _ hj hi, byte_permute _ hj hi, byte_permute _ hj hi, byte_xor]

theorem permute_inverse {j : Nat} (hj : j < 4) (v : Quad32) :
    permute (opposite j) (permute j v) = v := by
  have hp : ∀ k : Fin 4, ∀ i : Fin 16, pos k.val (pos (opposite k.val) i.val) = i.val := by decide +kernel
  apply eq_of_byte_eq
  intro i hi
  rw [permute_at _ (opposite_lt _) hi, permute_at _ hj (pos_lt _ _), hp ⟨j, hj⟩ ⟨i, hi⟩]

theorem permute_substitute {j : Nat} (hj : j < 4) (t : Nat) (v : Quad32) :
    substitute t (permute j v) = permute j (substitute t v) := by
  apply eq_of_byte_eq
  intro i hi
  rw [byte_substitute _ _ hi, permute_at _ hj hi, permute_at _ hj hi, byte_substitute _ _ (pos_lt _ _)]

theorem layout_forward {j : Nat} (hj : j < 4) (v : Quad32) :
    permute ((j + 1) % 4) (encode v) = permute j (encode (shiftRows v)) := by
  have hp : ∀ k : Fin 4, ∀ i : Fin 16, pos ((k.val + 1) % 4) i.val = pos 1 (pos k.val i.val) := by
    decide +kernel
  apply eq_of_byte_eq
  intro i hi
  rw [permute_at _ (by omega) hi, permute_at _ hj hi, byte_encode _ (pos_lt _ _),
    byte_encode _ (pos_lt _ _), byte_shiftRows _ (pos_lt _ _), hp ⟨j, hj⟩ ⟨i, hi⟩]
  simp [pos]

theorem layout_inverse {j : Nat} (hj : j < 4) (v : Quad32) :
    permute ((j + 3) % 4) (inverseBasis v) = permute j (inverseBasis (invShiftRows v)) := by
  have hp : ∀ k : Fin 4, ∀ i : Fin 16,
      let t := pos k.val i.val
      pos ((k.val + 3) % 4) i.val = t % 4 + 4 * ((t / 4 + 4 - t % 4) % 4) := by decide +kernel
  apply eq_of_byte_eq
  intro i hi
  rw [permute_at _ (by omega) hi, permute_at _ hj hi, byte_inverseBasis _ (pos_lt _ _),
    byte_inverseBasis _ (pos_lt _ _), byte_invShiftRows _ (pos_lt _ _), hp ⟨j, hj⟩ ⟨i, hi⟩]

/-- Rotate a column in the opposite direction to `spin`. -/
def unspin (v : Quad32) := XBinOp.eval .pshufb v (row 15)

theorem byte_unspin (v : Quad32) {i : Nat} (hi : i < 16) :
    byte (unspin v) i = byte v (atRow i 3) := by
  apply byte_shuffle v _ hi
  interval_cases i <;> decide

private def selects (t i : Nat) : Nat := ((byte (row t) i).extractLsb' 0 4).toNat

/-- Each forward rotation compensates for the ShiftRows layout of its key. -/
theorem rotate_layout {j : Nat} (hj : j < 4) (v : Quad32) :
    XBinOp.eval .pshufb (permute j v) (row (11 + opposite j)) = permute j (spin v) := by
  have hp : ∀ k : Fin 4, ∀ i : Fin 16,
      let t := 11 + opposite k.val
      (byte (row t) i.val).msb = false ∧ selects t i.val < 16 ∧
      pos k.val (selects t i.val) = atRow (pos k.val i.val) 1 := by decide +kernel
  apply eq_of_byte_eq
  intro i hi
  obtain ⟨hm, hb, he⟩ := hp ⟨j, hj⟩ ⟨i, hi⟩
  rw [byte_shuffle _ _ hi (n := selects (11 + opposite j) i) ⟨hm, rfl⟩, permute_at _ hj hb,
    permute_at _ hj hi, byte_spin _ (pos_lt _ _), he]

theorem unrotate_layout {j : Nat} (hj : j < 4) (v : Quad32) :
    XBinOp.eval .pshufb (permute j v) (row (15 + opposite j)) = permute j (unspin v) := by
  have hp : ∀ k : Fin 4, ∀ i : Fin 16,
      let t := 15 + opposite k.val
      (byte (row t) i.val).msb = false ∧ selects t i.val < 16 ∧
      pos k.val (selects t i.val) = atRow (pos k.val i.val) 3 := by decide +kernel
  apply eq_of_byte_eq
  intro i hi
  obtain ⟨hm, hb, he⟩ := hp ⟨j, hj⟩ ⟨i, hi⟩
  rw [byte_shuffle _ _ hi (n := selects (15 + opposite j) i) ⟨hm, rfl⟩, permute_at _ hj hb,
    permute_at _ hj hi, byte_unspin _ (pos_lt _ _), he]

/-- The forward round's three shuffles, with the key added before mixing. -/
def forwardMix (f g v k : Quad32) : Quad32 :=
  let u := substitute 5 v ^^^ k
  let w := XBinOp.eval .pshufb u f ^^^ substitute 7 v
  XBinOp.eval .pshufb w f ^^^ (XBinOp.eval .pshufb u g ^^^ w)

/-- Three rotations of the inverse round interleave its four coefficients. -/
def inverseMix (f v k : Quad32) : Quad32 :=
  let u := XBinOp.eval .pshufb (k ^^^ substitute 39 v) f ^^^ substitute 41 v
  let w := XBinOp.eval .pshufb u f ^^^ substitute 43 v
  XBinOp.eval .pshufb w f ^^^ substitute 45 v

private theorem forward_column (v k : Quad32) :
    let u := substitute 5 (encode v) ^^^ forwardKey (encode k)
    let w := spin u ^^^ substitute 7 (encode v)
    spin w ^^^ (unspin u ^^^ w) = encode (mixColumns (subBytes v) ^^^ k) := by
  have hc (i : Nat) (hi : i < 16) : byte (row 24) i = changeByte 3 0x63 := by
    interval_cases i <;> decide
  have xt (x : BitVec 8) : xtime (x ^^^ 0x63) = xtime x ^^^ xtime 0x63 := by
    unfold xtime
    bv_decide
  apply eq_of_byte_eq
  intro i hi
  have hr (q : Quad32) : byte (mixColumns q) i =
      xtime (byte q i) ^^^ xtime (byte q (atRow i 1)) ^^^ byte q (atRow i 1) ^^^
        byte q (atRow i 2) ^^^ byte q (atRow i 3) := by
    rw [mixColumns_eq, fips197MixColumns, byte_ofBytes _ hi]
    change xtime (byte q (atRow i 0)) ^^^ _ ^^^ _ ^^^ _ ^^^ _ = _
    rw [show atRow i 0 = i by unfold atRow; omega]
    rfl
  simp (disch := solve | apply atRow_lt hi | exact hi) only [byte_xor, byte_spin, byte_unspin,
    byte_forwardKey, substitute_encode, byte_encode, substitute_double, atRow_add, Nat.reduceAdd,
    Nat.reduceMod, show atRow i 0 = i by unfold atRow; omega, hr, byte_subBytes, hc, xt, linear]
  bv_decide

private theorem inverse_column (v k : Quad32) :
    let u := spin (spin (inverseBasis k) ^^^ substitute 39 (inverseBasis v)) ^^^ substitute 41 (inverseBasis v)
    let w := spin u ^^^ substitute 43 (inverseBasis v)
    spin w ^^^ substitute 45 (inverseBasis v) = inverseBasis (invMixColumns (invSubBytes v) ^^^ k) := by
  apply eq_of_byte_eq
  intro i hi
  have hr (q : Quad32) : byte (invMixColumns q) i =
      gfMul (byte q i) 14 ^^^ gfMul (byte q (atRow i 1)) 11 ^^^ gfMul (byte q (atRow i 2)) 13 ^^^
        gfMul (byte q (atRow i 3)) 9 := by
    rw [invMixColumns_eq, fips197InvMixColumns, byte_ofBytes _ hi]
    change gfMul (byte q (atRow i 0)) 14 ^^^ _ ^^^ _ ^^^ _ = _
    rw [show atRow i 0 = i by unfold atRow; omega]
    rfl
  simp (disch := solve | apply atRow_lt hi | exact hi) only [byte_xor, byte_spin, byte_inverseBasis,
    atRow_add, Nat.reduceAdd, Nat.reduceMod, show atRow i 0 = i by unfold atRow; omega,
    hr, byte_invSubBytes, inverse_linear]
  rw [(inverse_substitute v (atRow_lt hi 3)).1, (inverse_substitute v (atRow_lt hi 2)).2.1,
    (inverse_substitute v (atRow_lt hi 1)).2.2.1, (inverse_substitute v hi).2.2.2.1]
  ac_rfl

/-- In both encryption cores the mask index is the opposite of the key's. -/
theorem forward_mix {j : Nat} (hj : j < 4) (v k : Quad32) :
    forwardMix (row (11 + opposite j)) (row (15 + opposite j))
      (permute ((j + 1) % 4) (encode v)) (permute j (forwardKey (encode k))) =
      permute j (encode (evalRound v k)) := by
  rw [layout_forward hj]
  simp only [forwardMix, permute_substitute hj, ← permute_xor hj, rotate_layout hj, unrotate_layout hj]
  rw [forward_column, subBytes_shiftRows, evalRound]

/-- The decryption core consumes the key with InvMixColumns already applied. -/
theorem inverse_mix {j : Nat} (hj : j < 4) (v k : Quad32) :
    inverseMix (row (11 + opposite j)) (permute ((j + 3) % 4) (inverseBasis v))
      (permute j (backwardKey (encode k))) =
      permute j (inverseBasis (eqInvRound v (invMixColumns k))) := by
  rw [layout_inverse hj, backwardKey_encode]
  simp only [inverseMix, permute_substitute hj, ← permute_xor hj, rotate_layout hj]
  rw [inverse_column, invSubBytes_invShiftRows, eqInvRound]

/-- The inverse core rotates the mask by one word after every round. -/
theorem inverse_mask {j : Nat} (hj : j < 4) :
    let m := row (11 + opposite j)
    alignRight m m 12 = row (11 + opposite ((j + 1) % 4)) := by
  interval_cases j <;> decide

theorem inverse_initial (v k : Quad32) :
    lookup (row 38) (v >>> 4) ^^^ (lookup (row 37) v ^^^ inverseBasis k) =
      inverseBasis (v ^^^ k) := by
  apply eq_of_byte_eq
  intro i hi
  rw [← BitVec.xor_assoc, byte_xor, transform_byte 37 _ hi, byte_inverseBasis _ hi,
    byte_inverseBasis _ hi, byte_xor, BitVec.xor_assoc]
  simp only [inverse_linear]

/-- Last key written by the forward schedule, in the output basis. -/
def outputKey (j : Nat) (k : Quad32) : Quad32 :=
  let u := permute j (encode k) ^^^ row 24
  lookup (row 26) (u >>> 4) ^^^ lookup (row 25) u

private theorem output_key {j i : Nat} (hj : j < 4) (hi : i < 16) (k : Quad32) :
    byte (outputKey j k) i = byte k (pos j i) ^^^ 0x63 := by
  have hc : byte (row 24) i = changeByte 3 0x63 := by interval_cases i <;> decide
  have ht : ∀ x : BitVec 8, changeByte 25 (changeByte 3 x) = x := by decide +kernel
  rw [outputKey, transform_byte 25 _ hi, byte_xor, permute_at _ hj hi,
    byte_encode _ (pos_lt _ _), hc, ← linear, ht]

/-- The final forward S-box and key both omit the same affine constant. -/
theorem forward_last {j : Nat} (hj : j < 4) (v k : Quad32) :
    permute (opposite j) (substitute 9 (permute ((j + 1) % 4) (encode v)) ^^^ outputKey j k) =
      shiftRows (subBytes v) ^^^ k := by
  rw [layout_forward hj, permute_substitute hj, ← subBytes_shiftRows]
  refine Eq.trans (congrArg (permute (opposite j)) ?_) (permute_inverse hj _)
  apply eq_of_byte_eq
  intro i hi
  rw [byte_xor, permute_at _ hj hi, substitute_last _ (pos_lt _ _), output_key hj hi,
    permute_at _ hj hi, byte_xor, byte_subBytes _ (pos_lt _ _)]
  bv_decide

/-- The inverse core's final key is the permuted input key. -/
theorem inverse_last {j : Nat} (hj : j < 4) (v k : Quad32) :
    permute (opposite j) (substitute 47 (permute ((j + 3) % 4) (inverseBasis v)) ^^^ permute j k) =
      invShiftRows (invSubBytes v) ^^^ k := by
  rw [layout_inverse hj, permute_substitute hj, ← permute_xor hj, permute_inverse hj,
    ← invSubBytes_invShiftRows]
  congr 1
  apply eq_of_byte_eq
  intro i hi
  exact (inverse_substitute _ hi).2.2.2.2.trans (byte_invSubBytes _ hi).symm

end Rind.X86_64.Vpaes
