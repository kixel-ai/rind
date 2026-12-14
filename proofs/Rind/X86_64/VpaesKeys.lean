module
public import Rind.X86_64.VpaesMangle
import VerifiedGarbage.Proof.Gcm.X86_64.Rev
import Std.Tactic.BVDecide
@[expose] public section

/-!
# The vpaes round-key representations

Each step expands in the same basis in both directions. Decryption
changes basis at the store and includes InvMixColumns on middle keys.
-/

namespace Rind.X86_64.Vpaes
open VG
open VG.X86_64 hiding byte ofBytes
open rind.vale rind.simd

/-- Row displacement within one AES column. -/
def atRow (i k : Nat) := i / 4 * 4 + (i % 4 + k) % 4

theorem atRow_lt {i : Nat} (hi : i < 16) (k : Nat) : atRow i k < 16 := by
  unfold atRow
  omega

theorem atRow_add (i a b : Nat) :
    atRow (atRow i a) b = atRow i ((a + b) % 4) := by
  unfold atRow
  omega

theorem byte_shuffle (v mask : Quad32) {i n : Nat} (hi : i < 16)
    (h : (byte mask i).msb = false ∧ ((byte mask i).extractLsb' 0 4).toNat = n) :
    byte (XBinOp.eval .pshufb v mask) i = byte v n := by
  unfold XBinOp.eval
  have e := VG.Proof.Gcm.X86_64.byte_ofBytes (fun j =>
    let c := byte mask j
    if c.msb then 0 else byte v (c.extractLsb' 0 4).toNat) hi
  simp only [h.1, h.2, Bool.false_eq_true, ite_false] at e
  exact e

theorem byte_spin (v : Quad32) {i : Nat} (hi : i < 16) :
    byte (spin v) i = byte v (atRow i 1) := by
  apply byte_shuffle v _ hi
  have h : ∀ j : Fin 16, (byte (row 11) j.val).msb = false ∧
      ((byte (row 11) j.val).extractLsb' 0 4).toNat = atRow j.val 1 := by decide +kernel
  exact h ⟨i, hi⟩

/-- Rows 19–22 hold powers zero through three of ShiftRows. -/
theorem byte_permute (v : Quad32) {j i : Nat} (hj : j < 4) (hi : i < 16) :
    byte (permute j v) i = byte v (i % 4 + 4 * ((i / 4 + j * (i % 4)) % 4)) := by
  apply byte_shuffle v _ hi
  have h : ∀ k : Fin 4, ∀ l : Fin 16, (byte (row (19 + k.val)) l.val).msb = false ∧
      ((byte (row (19 + k.val)) l.val).extractLsb' 0 4).toNat =
        l.val % 4 + 4 * ((l.val / 4 + k.val * (l.val % 4)) % 4) := by decide +kernel
  exact h ⟨j, hj⟩ ⟨i, hi⟩

/-- The stored forward key XORs the other three rows. -/
theorem byte_forwardKey (v : Quad32) {i : Nat} (hi : i < 16) :
    byte (forwardKey (encode v)) i =
      changeByte 3 (byte v (atRow i 1) ^^^ byte v (atRow i 2) ^^^ byte v (atRow i 3) ^^^ 0x63) := by
  have c : ∀ j : Fin 16, byte (row 24) j.val = changeByte 3 0x63 := by decide +kernel
  have hc (j : Nat) (hj : j < 16) : byte (row 24) j = changeByte 3 0x63 := c ⟨j, hj⟩
  simp (disch := solve | apply atRow_lt hi | exact hi) only
    [forwardKey, byte_xor, byte_spin, atRow_add, Nat.reduceAdd, Nat.reduceMod, byte_encode, hc, linear]
  ac_rfl

/-- Decryption rotates InvMixColumns once and adds the offset in its
own basis. The 0xe8 in row 34 accounts for that offset. -/
theorem backwardKey_encode (v : Quad32) :
    backwardKey (encode v) = spin (inverseBasis (invMixColumns v)) := by
  have t29 : ∀ b : BitVec 8, changeByte 29 (changeByte 3 b) = changeByte 37 (gfMul b 13) := by decide +kernel
  have t31 : ∀ b : BitVec 8, changeByte 31 (changeByte 3 b) = changeByte 37 (gfMul b 11) := by decide +kernel
  have t33 : ∀ b : BitVec 8, changeByte 33 (changeByte 3 b) =
      changeByte 37 (gfMul b 14) ^^^ changeByte 37 0x63 := by decide +kernel
  have t35 : ∀ b : BitVec 8, changeByte 35 (changeByte 3 b) = changeByte 37 (gfMul b 9) := by decide +kernel
  apply eq_of_byte_eq
  intro i hi
  have e0 : atRow i 0 = i := by unfold atRow; omega
  rw [byte_spin _ hi, byte_inverseBasis _ (atRow_lt hi _), invMixColumns_eq, fips197InvMixColumns,
    byte_ofBytes _ (atRow_lt hi _)]
  change _ = changeByte 37 ((gfMul (byte v (atRow (atRow i 1) 0)) 14 ^^^
    gfMul (byte v (atRow (atRow i 1) 1)) 11 ^^^ gfMul (byte v (atRow (atRow i 1) 2)) 13 ^^^
    gfMul (byte v (atRow (atRow i 1) 3)) 9) ^^^ 0x63)
  have step (t : Nat) (w acc : Quad32) {j : Nat} (hj : j < 16) :
      byte (lookup (row (t+1)) (w >>> 4) ^^^ (lookup (row t) w ^^^ acc)) j =
        changeByte t (byte w j) ^^^ byte acc j := by
    rw [← BitVec.xor_assoc, byte_xor, transform_byte t _ hj]
  unfold backwardKey partialKey
  rw [step 35 _ _ hi, byte_spin _ hi, step 33 _ _ (atRow_lt hi _), byte_spin _ (atRow_lt hi _),
    step 31 _ _ (atRow_lt (atRow_lt hi _) _), byte_spin _ (atRow_lt (atRow_lt hi _) _),
    transform_byte 29 _ (atRow_lt (atRow_lt (atRow_lt hi _) _) _)]
  simp (disch := solve | apply atRow_lt hi | exact hi) only
    [atRow_add, Nat.reduceAdd, Nat.reduceMod, e0, byte_encode, t29, t31, t33, t35, inverse_linear]
  ac_rfl

/-! ## Expansion windows for the three key lengths -/

theorem expand128 (s : State) (key : List (BitVec 32)) (i : Nat) (hi : i < 10)
    (hs : Constants s) (h : Hot s) (h0 : s.vg.xmm .xmm0 = encode (roundKey .AES_128 key i))
    (h7 : s.vg.xmm .xmm7 = s.vg.xmm .xmm0) (h8 : s.vg.xmm .xmm8 = rcon i) :
    WP isa scheduleRound s fun t => Expanded s t (roundKey .AES_128 key (i + 1)) (rcon (i + 1)) := by
  have last : lane32 (roundKey .AES_128 key i) 3 = keyWord .AES_128 key (4 * i + 3) := by
    rw [roundKey, (lane32_mkfour _ _ _ _).2.2.2]
  rw [roundKey128_succ, ← last]
  exact round_spec s _ _ i hi hs h h0 (h7.trans h0) h8

theorem expand256_even (s : State) (key : List (BitVec 32)) (i : Nat) (hi : i < 7)
    (hs : Constants s) (h : Hot s) (h0 : s.vg.xmm .xmm0 = encode (roundKey .AES_256 key (2 * i + 1)))
    (h7 : s.vg.xmm .xmm7 = encode (roundKey .AES_256 key (2 * i))) (h8 : s.vg.xmm .xmm8 = rcon i) :
    WP isa scheduleRound s fun t => Expanded s t (roundKey .AES_256 key (2 * i + 2)) (rcon (i + 1)) := by
  rw [roundKey256_even]
  exact round_spec s _ _ i (by omega) hs h h0 h7 h8

theorem expand256_odd (s : State) (key : List (BitVec 32)) (i : Nat)
    (hs : Constants s) (h : Hot s)
    (h0 : s.vg.xmm .xmm0 = shufDwords (encode (roundKey .AES_256 key (2 * i + 2))) 0xff)
    (h7 : s.vg.xmm .xmm7 = encode (roundKey .AES_256 key (2 * i + 1))) :
    WP isa scheduleLowRound s fun t =>
      Expanded s t (roundKey .AES_256 key (2 * i + 3)) (s.vg.xmm .xmm8) := by
  rw [roundKey256_odd]
  rw [replicate_last] at h0
  exact low_round_spec s _ _ hs h h0 h7

/-- Two trailing words of a six-word group, as held in XMM6. -/
def tail192 (key : List (BitVec 32)) (i : Nat) : Quad32 :=
  mkfour 0 0 (keyWord .AES_192 key (6 * i + 4)) (keyWord .AES_192 key (6 * i + 5))

theorem expand192 (s : State) (key : List (BitVec 32)) (i : Nat) (hi : i < 8) (src : Quad32)
    (hs : Constants s) (h : Hot s) (h0 : s.vg.xmm .xmm0 = encode src)
    (hl : lane32 src 3 = keyWord .AES_192 key (6 * i + 5))
    (h7 : s.vg.xmm .xmm7 = encode (rind.vale.key192 key i)) (h8 : s.vg.xmm .xmm8 = rcon i) :
    WP isa scheduleRound s fun t => Expanded s t (rind.vale.key192 key (i + 1)) (rcon (i + 1)) := by
  rw [key192_succ, ← hl]
  exact round_spec s _ _ i (by omega) hs h h0 h7 h8

/-- The first store of a three-key group straddles two expansions. -/
theorem join192 (key : List (BitVec 32)) (k : Nat) :
    alignRight (encode (rind.vale.key192 key (2 * k + 1))) (encode (tail192 key (2 * k))) 8 =
      encode (roundKey .AES_192 key (3 * k + 1)) := by
  rw [roundKey192_odd1, rind.vale.key192, (lane32_mkfour _ _ _ _).1, (lane32_mkfour _ _ _ _).2.1,
    tail192, encode_four, encode_four, encode_four]
  unfold alignRight mkfour
  bv_decide

/-- The upper half of each new window is the tail for the next expansion. -/
def window192 (key : List (BitVec 32)) (i : Nat) : Quad32 :=
  let a := rind.vale.key192 key i
  mkfour (lane32 a 2) (lane32 a 3) (keyWord .AES_192 key (6 * i + 4)) (keyWord .AES_192 key (6 * i + 5))

theorem window192_last (key : List (BitVec 32)) (i : Nat) :
    lane32 (window192 key i) 3 = keyWord .AES_192 key (6 * i + 5) :=
  (lane32_mkfour _ _ _ _).2.2.2

theorem window192_odd (key : List (BitVec 32)) (k : Nat) :
    window192 key (2 * k + 1) = roundKey .AES_192 key (3 * k + 2) := (roundKey192_odd2 key k).symm

private theorem smear_window (key : List (BitVec 32)) (i : Nat) :
    smear (encode (tail192 key i)) (encode (rind.vale.key192 key (i + 1))) =
      encode (window192 key (i + 1)) := by
  rw [tail192, window192, rind.vale.key192, encode_four, encode_four]
  simp only [(lane32_mkfour _ _ _ _).2.2.1, (lane32_mkfour _ _ _ _).2.2.2,
    show 6 * (i + 1) + 3 = 6 * i + 9 by omega, show 6 * (i + 1) + 4 = 6 * i + 10 by omega,
    show 6 * (i + 1) + 5 = 6 * i + 11 by omega, keyWord192_5, keyWord192_4, encode_four, encodeWord_xor]
  unfold smear dword ofDwords mkfour
  bv_decide

/-- The two-word recurrence, including the cleared low half on return. -/
theorem expand192_tail (s : State) (key : List (BitVec 32)) (i : Nat)
    (h6 : s.vg.xmm .xmm6 = encode (tail192 key i))
    (h7 : s.vg.xmm .xmm7 = encode (rind.vale.key192 key (i + 1))) :
    WP isa schedule192Smear s fun t =>
      t = { s with vg := (s.vg.setXmm .xmm0 (encode (window192 key (i + 1))) |>.setXmm .xmm1 0
        |>.setXmm .xmm6 (encode (tail192 key (i + 1)))) } := by
  have z : encodeWord 0 = 0 := by decide +kernel
  refine WP.mono (smear_spec s ?_) ?_
  · rw [h6, tail192, encode_four, z]
    unfold mkfour qword
    bv_decide
  intro t ht
  simp only [h6, h7, smear_window] at ht
  rw [ht]
  have e : qword (encode (window192 key (i + 1))) 1 ++ 0#64 = encode (tail192 key (i + 1)) := by
    simp only [window192, tail192, encode_four, z]
    unfold qword mkfour
    bv_decide
  rw [e]

end Rind.X86_64.Vpaes
