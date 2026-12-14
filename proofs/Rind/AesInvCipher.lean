module
public import Rind.Aes
public import Rind.AesSbox
@[expose] public section

/-!
# FIPS 197's inverse cipher

The bitsliced AES decrypts with FIPS 197's `InvCipher` (section 5.3) under the
cipher's own round keys, builds the inverse S-box from the forward one between
two inverse affine maps, and builds `InvMixColumns` as `MixColumns` after a
`[05 00 04 00]` step. This proves each of those `rind.vale.aesDecrypt`'s
`EqInvCipher` and its round functions, on any target.
-/

namespace rind.vale

/-- The inverse of the S-box's affine transformation, as `fips197InvSbox`
applies it. -/
def invAffine (b : BitVec 8) : BitVec 8 :=
  b.rotateLeft 1 ^^^ b.rotateLeft 3 ^^^ b.rotateLeft 6 ^^^ 0x05

/-- Whether `fips197InvSbox` is the S-box table between two `invAffine`s on
the 16 bytes from `lo`. -/
def invSboxAgrees (lo : Nat) : Bool :=
  (List.range' lo 16).all fun n =>
    fips197InvSbox (BitVec.ofNat 8 n) == invAffine (sboxTree (invAffine (BitVec.ofNat 8 n)))

/-! Sixteen bytes a declaration, as `Rind.AesSbox`'s checks, bound the
kernel's reduction memory. -/

theorem invSboxAgrees_0 : invSboxAgrees 0 = true := by decide +kernel
theorem invSboxAgrees_1 : invSboxAgrees 16 = true := by decide +kernel
theorem invSboxAgrees_2 : invSboxAgrees 32 = true := by decide +kernel
theorem invSboxAgrees_3 : invSboxAgrees 48 = true := by decide +kernel
theorem invSboxAgrees_4 : invSboxAgrees 64 = true := by decide +kernel
theorem invSboxAgrees_5 : invSboxAgrees 80 = true := by decide +kernel
theorem invSboxAgrees_6 : invSboxAgrees 96 = true := by decide +kernel
theorem invSboxAgrees_7 : invSboxAgrees 112 = true := by decide +kernel
theorem invSboxAgrees_8 : invSboxAgrees 128 = true := by decide +kernel
theorem invSboxAgrees_9 : invSboxAgrees 144 = true := by decide +kernel
theorem invSboxAgrees_10 : invSboxAgrees 160 = true := by decide +kernel
theorem invSboxAgrees_11 : invSboxAgrees 176 = true := by decide +kernel
theorem invSboxAgrees_12 : invSboxAgrees 192 = true := by decide +kernel
theorem invSboxAgrees_13 : invSboxAgrees 208 = true := by decide +kernel
theorem invSboxAgrees_14 : invSboxAgrees 224 = true := by decide +kernel
theorem invSboxAgrees_15 : invSboxAgrees 240 = true := by decide +kernel

/-- The inverse S-box is the S-box between two inverse affine maps. -/
theorem invSbox_eq_affine (c : BitVec 8) : invSbox c = invAffine (sbox (invAffine c)) := by
  have chunk : ∀ k < 16, invSboxAgrees (16 * k) = true
    | 0, _ => invSboxAgrees_0 | 1, _ => invSboxAgrees_1 | 2, _ => invSboxAgrees_2
    | 3, _ => invSboxAgrees_3 | 4, _ => invSboxAgrees_4 | 5, _ => invSboxAgrees_5
    | 6, _ => invSboxAgrees_6 | 7, _ => invSboxAgrees_7 | 8, _ => invSboxAgrees_8
    | 9, _ => invSboxAgrees_9 | 10, _ => invSboxAgrees_10 | 11, _ => invSboxAgrees_11
    | 12, _ => invSboxAgrees_12 | 13, _ => invSboxAgrees_13 | 14, _ => invSboxAgrees_14
    | 15, _ => invSboxAgrees_15 | _ + 16, h => absurd h (by omega)
  have h := chunk (c.toNat / 16) (by omega)
  rw [invSboxAgrees, List.all_eq_true] at h
  have := h c.toNat (by simp only [List.mem_range'_1]; omega)
  rw [invSbox_eq, sbox_eq_tree]
  simpa using this

/-! ## `InvMixColumns` -/

/-- The `[05 00 04 00]` step: each byte `a` of a column becomes
`04·(a ⊕ a') ⊕ a`, where `a'` is the byte two rows on. -/
def mul05Columns (q : Quad32) : Quad32 := ofBytes fun i =>
  let a k := byte q (i / 4 * 4 + (i % 4 + k) % 4)
  xtime (xtime (a 0 ^^^ a 2)) ^^^ a 0

private def m05 (x y : BitVec 8) : BitVec 8 := xtime (xtime (x ^^^ y)) ^^^ x

/-- Whether `gfMul · c` is `f` on every byte. -/
def gfMulAgrees (c : BitVec 8) (f : BitVec 8 → BitVec 8) : Bool :=
  (List.range 256).all fun n => gfMul (BitVec.ofNat 8 n) c == f (BitVec.ofNat 8 n)

theorem gfMul_of_agrees {c : BitVec 8} {f : BitVec 8 → BitVec 8} (h : gfMulAgrees c f = true) (a : BitVec 8) :
    gfMul a c = f a := by
  rw [gfMulAgrees, List.all_eq_true] at h
  have := h a.toNat (by simp only [List.mem_range]; omega)
  simpa using this

/-! `InvMixColumns`'s constants as sums of powers of `xtime`. -/

theorem gfMul_0e : gfMulAgrees 0x0e fun a => xtime (xtime (xtime a)) ^^^ xtime (xtime a) ^^^ xtime a := by
  decide +kernel
theorem gfMul_0b : gfMulAgrees 0x0b fun a => xtime (xtime (xtime a)) ^^^ xtime a ^^^ a := by decide +kernel
theorem gfMul_0d : gfMulAgrees 0x0d fun a => xtime (xtime (xtime a)) ^^^ xtime (xtime a) ^^^ a := by
  decide +kernel
theorem gfMul_09 : gfMulAgrees 0x09 fun a => xtime (xtime (xtime a)) ^^^ a := by decide +kernel

private theorem invMix_column (a0 a1 a2 a3 : BitVec 8) :
    gfMul a0 0x0e ^^^ gfMul a1 0x0b ^^^ gfMul a2 0x0d ^^^ gfMul a3 0x09 =
      xtime (m05 a0 a2) ^^^ xtime (m05 a1 a3) ^^^ m05 a1 a3 ^^^ m05 a2 a0 ^^^ m05 a3 a1 := by
  rw [gfMul_of_agrees gfMul_0e, gfMul_of_agrees gfMul_0b, gfMul_of_agrees gfMul_0d, gfMul_of_agrees gfMul_09]
  simp only [m05, xtime]
  bv_decide

/-- `InvMixColumns` is `MixColumns` after the `[05 00 04 00]` step:
`[0e 0b 0d 09]` is `[02 03 01 01]` times `[05 00 04 00]`, as circulants. -/
theorem invMixColumns_eq_mix (q : Quad32) : invMixColumns q = mixColumns (mul05Columns q) := by
  apply eq_of_byte_eq
  intro i hi
  rw [invMixColumns_eq, mixColumns_eq, fips197InvMixColumns, fips197MixColumns, byte_ofBytes _ hi,
    byte_ofBytes _ hi]
  simp (disch := omega) only [mul05Columns, byte_ofBytes]
  have h := invMix_column (byte q (i / 4 * 4 + (i % 4 + 0) % 4)) (byte q (i / 4 * 4 + (i % 4 + 1) % 4))
    (byte q (i / 4 * 4 + (i % 4 + 2) % 4)) (byte q (i / 4 * 4 + (i % 4 + 3) % 4))
  simp only [m05] at h
  rw [h]
  interval_cases i <;> rfl

theorem xtime_xor (x y : BitVec 8) : xtime (x ^^^ y) = xtime x ^^^ xtime y := by
  simp only [xtime]; bv_decide

private theorem invMix_column_xor (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 8) :
    let f := fun a0 a1 a2 a3 : BitVec 8 =>
      xtime (m05 a0 a2) ^^^ xtime (m05 a1 a3) ^^^ m05 a1 a3 ^^^ m05 a2 a0 ^^^ m05 a3 a1
    f (a0 ^^^ b0) (a1 ^^^ b1) (a2 ^^^ b2) (a3 ^^^ b3) = f a0 a1 a2 a3 ^^^ f b0 b1 b2 b3 := by
  simp only [m05, xtime]
  bv_decide

/-- `InvMixColumns` is linear. -/
theorem invMixColumns_xor (a b : Quad32) : invMixColumns (a ^^^ b) = invMixColumns a ^^^ invMixColumns b := by
  apply eq_of_byte_eq
  intro i hi
  simp (disch := omega) only [byte_xor, invMixColumns_eq, fips197InvMixColumns, byte_ofBytes, invMix_column]
  exact invMix_column_xor _ _ _ _ _ _ _ _

/-! ## The inverse cipher -/

/-- `InvCipher`'s rounds `n` down to 1 under the cipher's round keys `w`, each
XORing round key `n`, then `InvMixColumns`, `InvShiftRows`, and `InvSubBytes`. -/
def invCipherRounds (w : List Quad32) (state : Quad32) : Nat → Quad32
  | 0 => state
  | round + 1 => invCipherRounds w (invSubBytes (invShiftRows (invMixColumns (state ^^^ w[round + 1]!)))) round

/-- FIPS 197's `InvCipher` (section 5.3) under the cipher's round keys `w`. -/
def invCipher (rounds : Nat) (input : Quad32) (w : List Quad32) : Quad32 :=
  invCipherRounds w (invSubBytes (invShiftRows (input ^^^ w[rounds]!))) (rounds - 1) ^^^ w[0]!

theorem invCipherRounds_congr {w w' : List Quad32} {n : Nat} (h : ∀ r ≤ n, w[r]! = w'[r]!) (s : Quad32) :
    invCipherRounds w s n = invCipherRounds w' s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [invCipherRounds, invCipherRounds, h (n + 1) le_rfl, ih (fun r hr => h r (by omega))]

theorem invCipher_congr {n : Nat} {input : Quad32} {w w' : List Quad32} (h : ∀ r ≤ n, w[r]! = w'[r]!) :
    invCipher n input w = invCipher n input w' := by
  rw [invCipher, invCipher, h n le_rfl, h 0 (Nat.zero_le _), invCipherRounds_congr (fun r hr => h r (by omega))]

theorem eqInvRoundKeys_get (alg : Algorithm) (w : List Quad32) {r : Nat} (hr : r ≤ nr alg) :
    (eqInvRoundKeys alg w)[r]! = if r = 0 ∨ r = nr alg then w[r]! else invMixColumns w[r]! := by
  rw [eqInvRoundKeys, getElem!_pos _ r (by simp; omega)]
  simp

private theorem invCipherRounds_eq (alg : Algorithm) (w : List Quad32) (t : Quad32) :
    ∀ r, r < nr alg →
      invCipherRounds w (invSubBytes (invShiftRows t)) r =
        invSubBytes (invShiftRows (eqInvRounds (eqInvRoundKeys alg w) t r)) := by
  intro r
  induction r generalizing t with
  | zero => intro _; rfl
  | succ r ih =>
    intro hr
    rw [invCipherRounds, eqInvRounds, eqInvRoundKeys_get alg w (by omega),
      ite_eq_right (by omega), invMixColumns_xor, ← invSubBytes_invShiftRows]
    exact ih _ (by omega)

/-- `InvCipher` under the cipher's round keys is `EqInvCipher` under
`KeyExpansionEIC`'s. -/
theorem invCipher_eq (alg : Algorithm) (input : Quad32) (w : List Quad32) :
    invCipher (nr alg) input w = eqInvCipher alg input (eqInvRoundKeys alg w) := by
  have h1 : 1 ≤ nr alg := by cases alg <;> decide
  simp only [invCipher, eqInvCipher]
  rw [invCipherRounds_eq alg w _ _ (by omega), invSubBytes_invShiftRows,
    eqInvRoundKeys_get alg w (le_refl _), ite_eq_left (Or.inr rfl), eqInvRoundKeys_get alg w (Nat.zero_le _),
    ite_eq_left (Or.inl rfl)]

end rind.vale
