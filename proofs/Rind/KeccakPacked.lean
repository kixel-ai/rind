module
public import Rind.Sha3
@[expose] public section

/-!
# SHAKE on one packed state, for the kernel to evaluate

`decide +kernel` takes seconds to squeeze a few hundred bytes from `Rind.Exec.Sha3`'s
sponge, since it unfolds each `BitVec` and `List` operation. Here the state is
one natural number, lane `i` in bits `64 * i` to `64 * i + 63`, and each step a
few operations the kernel does with GMP. They are applied by name, as the kernel
looks for them. `perm_ofBytes` proves the permutation the spec's, and
`absorb_short`, `squeeze_first` and `squeeze_add` the rest of the sponge, for a
message shorter than its rate.
-/

namespace rind.spec.packed

open rind.exec (iterate)

/-! ## Packed lanes -/

def pack : List (BitVec 64) → Nat
  | [] => 0
  | a :: L => 2 ^ 64 * pack L + a.toNat

@[simp] theorem getLsbD_default (i : Nat) : (default : BitVec 64).getLsbD i = false :=
  BitVec.getLsbD_zero

theorem testBit_pack (L : List (BitVec 64)) (i : Nat) :
    (pack L).testBit i = L[i / 64]!.getLsbD (i % 64) := by
  induction L generalizing i with
  | nil => simp [pack]
  | cons a L ih =>
    rw [pack, Nat.testBit_two_pow_mul_add _ a.isLt]
    split <;> rename_i h
    · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, List.getElem!_cons_zero, BitVec.getLsbD]
    · rw [ih, show i / 64 = (i - 64) / 64 + 1 by omega, show i % 64 = (i - 64) % 64 by omega,
        List.getElem!_cons_succ]

/-- XOR of lanes, the shorter list's missing ones zero. -/
def xorL : List (BitVec 64) → List (BitVec 64) → List (BitVec 64)
  | [], B => B
  | A, [] => A
  | a :: A, b :: B => (a ^^^ b) :: xorL A B

theorem pack_cons_xor (a b : BitVec 64) (p q : Nat) :
    (2 ^ 64 * p + a.toNat) ^^^ (2 ^ 64 * q + b.toNat) = 2 ^ 64 * (p ^^^ q) + (a ^^^ b).toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ a.isLt, Nat.testBit_two_pow_mul_add _ b.isLt,
    Nat.testBit_two_pow_mul_add _ (a ^^^ b).isLt]
  split <;> simp

theorem pack_cons_and (a b : BitVec 64) (p q : Nat) :
    (2 ^ 64 * p + a.toNat) &&& (2 ^ 64 * q + b.toNat) = 2 ^ 64 * (p &&& q) + (a &&& b).toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ a.isLt, Nat.testBit_two_pow_mul_add _ b.isLt,
    Nat.testBit_two_pow_mul_add _ (a &&& b).isLt]
  split <;> simp

theorem xor_pack : ∀ A B, Nat.xor (pack A) (pack B) = pack (xorL A B)
  | [], B => by rw [xorL]; exact Nat.zero_xor _
  | a :: A, [] => by rw [xorL]; exact Nat.xor_zero _; simp
  | a :: A, b :: B => by
    have h := xor_pack A B
    change pack A ^^^ pack B = _ at h
    rw [xorL, pack, pack, pack, ← h]
    exact pack_cons_xor ..

theorem and_pack : ∀ A B, Nat.land (pack A) (pack B) = pack (List.zipWith (· &&& ·) A B)
  | [], B => by rw [List.zipWith_nil_left]; exact Nat.zero_and _
  | a :: A, [] => by rw [List.zipWith_nil_right]; exact Nat.and_zero _
  | a :: A, b :: B => by
    have h := and_pack A B
    change pack A &&& pack B = _ at h
    rw [List.zipWith_cons_cons, pack, pack, pack, ← h]
    exact pack_cons_and ..

theorem shr_pack (L : List (BitVec 64)) (i : Nat) : Nat.shiftRight (pack L) (64 * i) = pack (L.drop i) := by
  change pack L >>> (64 * i) = _
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_shiftRight, testBit_pack, testBit_pack, List.getElem!_eq_getElem?_getD,
    List.getElem!_eq_getElem?_getD, List.getElem?_drop, show (64 * i + j) / 64 = i + j / 64 by omega,
    show (64 * i + j) % 64 = j % 64 by omega]

theorem shl_pack (L : List (BitVec 64)) (i : Nat) :
    Nat.shiftLeft (pack L) (64 * i) = pack (List.replicate i 0 ++ L) := by
  change pack L <<< (64 * i) = _
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.replicate_succ, List.cons_append, pack, ← ih, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    simp [Nat.mul_add, Nat.pow_add]; ring

theorem mod_pack (L : List (BitVec 64)) (i : Nat) : Nat.mod (pack L) (2 ^ (64 * i)) = pack (L.take i) := by
  change pack L % _ = _
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, testBit_pack, testBit_pack, List.getElem!_eq_getElem?_getD,
    List.getElem!_eq_getElem?_getD, List.getElem?_take]
  by_cases h : j < 64 * i
  · rw [ite_eq_left (show j / 64 < i by omega)]; simp [h]
  · rw [ite_eq_right (show ¬ j / 64 < i by omega)]; simp [h]

/-! ## The permutation -/

/-- Lane `i` of `s`. -/
def laneN (s i : Nat) : Nat := Nat.mod (Nat.shiftRight s (Nat.mul 64 i)) 0x10000000000000000

/-- Rotate a lane left by `r < 64`. -/
def rotN (a r : Nat) : Nat :=
  Nat.lor (Nat.mod (Nat.shiftLeft a r) 0x10000000000000000) (Nat.shiftRight a (Nat.sub 64 r))

/-- θ's column parities, from a state's planes. -/
def parity (s : Nat) : Nat :=
  Nat.mod (Nat.xor s (Nat.xor (Nat.shiftRight s 320) (Nat.xor (Nat.shiftRight s 640)
    (Nat.xor (Nat.shiftRight s 960) (Nat.shiftRight s 1280))))) (Nat.pow 2 320)

/-- The plane θ adds to each plane, from the parities. -/
def thetaPlane (c : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft
    (Nat.xor (laneN c 3) (rotN (laneN c 0) 1)) 64)
    (Nat.xor (laneN c 2) (rotN (laneN c 4) 1))) 64)
    (Nat.xor (laneN c 1) (rotN (laneN c 3) 1))) 64)
    (Nat.xor (laneN c 0) (rotN (laneN c 2) 1))) 64)
    (Nat.xor (laneN c 4) (rotN (laneN c 1) 1))

def theta (s d : Nat) : Nat :=
  Nat.xor s (Nat.xor d (Nat.xor (Nat.shiftLeft d 320) (Nat.xor (Nat.shiftLeft d 640)
    (Nat.xor (Nat.shiftLeft d 960) (Nat.shiftLeft d 1280)))))

/-- ρ and π: each lane rotated, in its new place. -/
def rhoPi (s : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (rotN (laneN s 21) 2) 64)
    (rotN (laneN s 15) 41)) 64)
    (rotN (laneN s 14) 39)) 64)
    (rotN (laneN s 8) 55)) 64)
    (rotN (laneN s 2) 62)) 64)
    (rotN (laneN s 23) 56)) 64)
    (rotN (laneN s 17) 15)) 64)
    (rotN (laneN s 11) 10)) 64)
    (rotN (laneN s 5) 36)) 64)
    (rotN (laneN s 4) 27)) 64)
    (rotN (laneN s 20) 18)) 64)
    (rotN (laneN s 19) 8)) 64)
    (rotN (laneN s 13) 25)) 64)
    (rotN (laneN s 7) 6)) 64)
    (rotN (laneN s 1) 1)) 64)
    (rotN (laneN s 22) 61)) 64)
    (rotN (laneN s 16) 45)) 64)
    (rotN (laneN s 10) 3)) 64)
    (rotN (laneN s 9) 20)) 64)
    (rotN (laneN s 3) 28)) 64)
    (rotN (laneN s 24) 14)) 64)
    (rotN (laneN s 18) 21)) 64)
    (rotN (laneN s 12) 43)) 64)
    (rotN (laneN s 6) 44)) 64)
    (rotN (laneN s 0) 0)

/-- χ and ι. The masks take lanes 0 to 3, 0, 0 to 2, and 0 and 1 of each plane. -/
def chi (rc b : Nat) : Nat :=
  Nat.xor rc (Nat.xor b (Nat.land
    (Nat.xor 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
      (Nat.xor (Nat.land (Nat.shiftRight b 64) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
        (Nat.shiftLeft (Nat.land b 0xffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff) 256)))
    (Nat.xor (Nat.land (Nat.shiftRight b 128) 0xffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff)
      (Nat.shiftLeft (Nat.land b 0xffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff) 192))))

def round (rc s : Nat) : Nat := chi rc (rhoPi (theta s (thetaPlane (parity s))))

def rounds : List Nat → Nat → Nat
  | [], s => s
  | rc :: l, s => rounds l (round rc s)

def roundConstants : List Nat :=
  [0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
   0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
   0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
   0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
   0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
   0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- KECCAK-f[1600] on a packed state. -/
def perm (s : Nat) : Nat := rounds roundConstants s

theorem laneN_pack (L : List (BitVec 64)) (i : Nat) : laneN (pack L) i = (L[i]!).toNat := by
  rw [laneN, show Nat.mul 64 i = 64 * i from rfl, shr_pack]
  change pack (L.drop i) % 2 ^ 64 = _
  rw [List.getElem!_eq_getElem?_getD, show L[i]? = (L.drop i)[0]? by simp]
  cases L.drop i with
  | nil => rfl
  | cons a l => simp [pack, Nat.mod_eq_of_lt a.isLt]

theorem rotN_toNat (a : BitVec 64) (r : Nat) (h : r < 64) : rotN a.toNat r = (a.rotateLeft r).toNat := by
  rw [BitVec.toNat_rotateLeft, Nat.mod_eq_of_lt h]
  rfl

theorem xor_toNat (a b : BitVec 64) : Nat.xor a.toNat b.toNat = (a ^^^ b).toNat := rfl

theorem push_lane (a : BitVec 64) (L : List (BitVec 64)) :
    Nat.lor (Nat.shiftLeft (pack L) 64) a.toNat = pack (a :: L) := by
  change (pack L <<< 64) ||| a.toNat = _
  rw [← Nat.shiftLeft_add_eq_or_of_lt a.isLt, Nat.shiftLeft_eq, pack, Nat.mul_comm]

theorem pack_one (a : BitVec 64) : a.toNat = pack [a] := by simp [pack]

set_option exponentiation.threshold 320 in
theorem parity_pack (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : BitVec 64) :
    parity (pack [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24]) = pack [a0 ^^^ (a5 ^^^ (a10 ^^^ (a15 ^^^ a20))), a1 ^^^ (a6 ^^^ (a11 ^^^ (a16 ^^^ a21))),
      a2 ^^^ (a7 ^^^ (a12 ^^^ (a17 ^^^ a22))), a3 ^^^ (a8 ^^^ (a13 ^^^ (a18 ^^^ a23))),
      a4 ^^^ (a9 ^^^ (a14 ^^^ (a19 ^^^ a24)))] := by
  rw [parity, show 320 = 64 * 5 from rfl, show 640 = 64 * 10 from rfl, show 960 = 64 * 15 from rfl,
    show 1280 = 64 * 20 from rfl]
  simp only [shr_pack, xor_pack]
  exact mod_pack _ 5

theorem thetaPlane_pack (c0 c1 c2 c3 c4 : BitVec 64) :
    thetaPlane (pack [c0, c1, c2, c3, c4]) = pack [c4 ^^^ c1.rotateLeft 1, c0 ^^^ c2.rotateLeft 1,
      c1 ^^^ c3.rotateLeft 1, c2 ^^^ c4.rotateLeft 1, c3 ^^^ c0.rotateLeft 1] := by
  simp only [thetaPlane, laneN_pack, rotN_toNat _ _ (show 1 < 64 by decide), xor_toNat]
  rw [pack_one (_ ^^^ _)]
  simp only [push_lane]
  rfl

theorem theta_pack (L : List (BitVec 64)) (d : List (BitVec 64)) :
    theta (pack L) (pack d) = pack (xorL L (xorL d (xorL (List.replicate 5 0 ++ d) (xorL (List.replicate 10 0 ++ d)
      (xorL (List.replicate 15 0 ++ d) (List.replicate 20 0 ++ d)))))) := by
  rw [theta, show 320 = 64 * 5 from rfl, show 640 = 64 * 10 from rfl, show 960 = 64 * 15 from rfl,
    show 1280 = 64 * 20 from rfl]
  simp only [shl_pack, xor_pack]

theorem rhoPi_pack (L : List (BitVec 64)) :
    rhoPi (pack L) = pack [L[0]!.rotateLeft 0, L[6]!.rotateLeft 44, L[12]!.rotateLeft 43, L[18]!.rotateLeft 21,
      L[24]!.rotateLeft 14, L[3]!.rotateLeft 28, L[9]!.rotateLeft 20, L[10]!.rotateLeft 3,
      L[16]!.rotateLeft 45, L[22]!.rotateLeft 61, L[1]!.rotateLeft 1, L[7]!.rotateLeft 6,
      L[13]!.rotateLeft 25, L[19]!.rotateLeft 8, L[20]!.rotateLeft 18, L[4]!.rotateLeft 27,
      L[5]!.rotateLeft 36, L[11]!.rotateLeft 10, L[17]!.rotateLeft 15, L[23]!.rotateLeft 56,
      L[2]!.rotateLeft 62, L[8]!.rotateLeft 55, L[14]!.rotateLeft 39, L[15]!.rotateLeft 41,
      L[21]!.rotateLeft 2] := by
  simp (disch := decide) only [rhoPi, laneN_pack, rotN_toNat]
  rw [pack_one (L[21]!.rotateLeft 2)]
  simp only [push_lane]

private theorem ones (x : BitVec 64) : 0xffffffffffffffff#64 ^^^ x = ~~~x := BitVec.allOnes_xor

private theorem and_ones (x : BitVec 64) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes

theorem chi_pack (rc b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 : BitVec 64) :
    chi rc.toNat (pack [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19,
      b20, b21, b22, b23, b24]) = pack
      [rc ^^^ (b0 ^^^ (~~~b1 &&& b2)), b1 ^^^ (~~~b2 &&& b3), b2 ^^^ (~~~b3 &&& b4),
       b3 ^^^ (~~~b4 &&& b0), b4 ^^^ (~~~b0 &&& b1), b5 ^^^ (~~~b6 &&& b7), b6 ^^^ (~~~b7 &&& b8),
       b7 ^^^ (~~~b8 &&& b9), b8 ^^^ (~~~b9 &&& b5), b9 ^^^ (~~~b5 &&& b6),
       b10 ^^^ (~~~b11 &&& b12), b11 ^^^ (~~~b12 &&& b13), b12 ^^^ (~~~b13 &&& b14),
       b13 ^^^ (~~~b14 &&& b10), b14 ^^^ (~~~b10 &&& b11), b15 ^^^ (~~~b16 &&& b17),
       b16 ^^^ (~~~b17 &&& b18), b17 ^^^ (~~~b18 &&& b19), b18 ^^^ (~~~b19 &&& b15),
       b19 ^^^ (~~~b15 &&& b16), b20 ^^^ (~~~b21 &&& b22), b21 ^^^ (~~~b22 &&& b23),
       b22 ^^^ (~~~b23 &&& b24), b23 ^^^ (~~~b24 &&& b20), b24 ^^^ (~~~b20 &&& b21)] := by
  have r1 (L) : Nat.shiftRight (pack L) 64 = pack (L.drop 1) := shr_pack L 1
  have r2 (L) : Nat.shiftRight (pack L) 128 = pack (L.drop 2) := shr_pack L 2
  have l3 (L) : Nat.shiftLeft (pack L) 192 = pack (List.replicate 3 0 ++ L) := shl_pack L 3
  have l4 (L) : Nat.shiftLeft (pack L) 256 = pack (List.replicate 4 0 ++ L) := shl_pack L 4
  rw [chi, pack_one rc,
    show 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = pack (List.replicate 25 0xffffffffffffffff) by decide +kernel,
    show 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = pack (List.replicate 5 [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0]).flatten by decide +kernel,
    show 0xffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff = pack (List.replicate 5 [0xffffffffffffffff, 0, 0, 0, 0]).flatten by decide +kernel,
    show 0xffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff = pack (List.replicate 5 [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0, 0]).flatten by decide +kernel,
    show 0xffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff = pack (List.replicate 5 [0xffffffffffffffff, 0xffffffffffffffff, 0, 0, 0]).flatten by decide +kernel]
  simp only [r1, r2, l3, l4, and_pack, xor_pack]
  simp [xorL, List.replicate_succ, ones, and_ones, pack]

theorem round_pack (rc : BitVec 64) (L : List (BitVec 64)) (h : L.length = 25) :
    round rc.toNat (pack L) = pack (keccakRound rc L) := by
  match L, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24], _ =>
  rw [round, parity_pack, thetaPlane_pack, theta_pack, rhoPi_pack, chi_pack]
  simp [xorL, List.replicate_succ, keccakRound, keccakRoundWith, BitVec.xor_comm rc]

theorem rounds_append (l : List Nat) (rc s : Nat) : rounds (l ++ [rc]) s = round rc (rounds l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => exact ih _

theorem length_keccak (n : Nat) (L : List (BitVec 64)) (h : L.length = 25) : (keccak n L).length = 25 := by
  cases n with
  | zero => exact h
  | succ n => rfl

theorem perm_pack (L : List (BitVec 64)) (h : L.length = 25) : perm (pack L) = pack (keccak 24 L) := by
  have hc : roundConstants = keccakRoundConstants.map BitVec.toNat := by decide
  have go (n : Nat) (hn : n ≤ 24) :
      rounds ((keccakRoundConstants.take n).map BitVec.toNat) (pack L) = pack (keccak n L) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hl : n < keccakRoundConstants.length := by simp [keccakRoundConstants]; omega
      rw [List.take_succ_eq_append_getElem hl, List.map_append, List.map_singleton, rounds_append,
        ih (by omega), round_pack _ _ (length_keccak n L h), keccak, getElem!_pos _ n hl]
  rw [perm, hc]
  exact go 24 (le_refl _)

/-! ## Bytes -/

/-- The number whose bytes are `S`'s, least significant first. -/
def ofBytes : List Byte → Nat
  | [] => 0
  | a :: S => Nat.add (Nat.mul 256 (ofBytes S)) a.toNat

/-- The low `n` bytes of `s`, least significant first. -/
def toBytes : Nat → Nat → List Byte
  | 0, _ => []
  | n + 1, s => BitVec.ofNat 8 s :: toBytes n (Nat.shiftRight s 8)

theorem testBit_ofBytes (S : List Byte) (i : Nat) :
    (ofBytes S).testBit i = S[i / 8]!.toNat.testBit (i % 8) := by
  induction S generalizing i with
  | nil => simp [ofBytes]
  | cons a S ih =>
    rw [ofBytes]
    change (2 ^ 8 * ofBytes S + a.toNat).testBit i = _
    rw [Nat.testBit_two_pow_mul_add _ a.isLt]
    split <;> rename_i h
    · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, List.getElem!_cons_zero]
    · rw [ih, show i / 8 = (i - 8) / 8 + 1 by omega, show i % 8 = (i - 8) % 8 by omega,
        List.getElem!_cons_succ]

theorem ofBytes_stateBytes (L : List (BitVec 64)) : ofBytes (stateBytes L) = pack L := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_ofBytes, testBit_pack, stateBytes, exec.bytesLE_eq, testBit_flatMap_toLEBytes _ _ _ (by omega),
    BitVec.getElem!_eq_testBit_toNat, ← BitVec.getLsbD]
  congr 2 <;> omega

theorem pack_stateLanes (S : List Byte) (h : S.length ≤ 200) : pack (stateLanes S) = ofBytes S := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_ofBytes, testBit_pack]
  by_cases hi : i < 1600
  · have := congrArg (fun v : Vector Bool Spec.SHA3.b => v[i]'hi) (lanesToString_stateLanes S)
    simpa [lanesToString, bitsOf] using this
  · rw [getElem!_neg _ _ (by simp [stateLanes]; omega), getElem!_neg _ _ (by omega)]
    simp

theorem perm_ofBytes (S : List Byte) (h : S.length ≤ 200) : perm (ofBytes S) = ofBytes (keccakF S) := by
  rw [keccakF, ofBytes_stateBytes, ← perm_pack _ (by simp [stateLanes]), pack_stateLanes S h]

theorem ofBytes_append (A B : List Byte) :
    ofBytes (A ++ B) = ofBytes A ^^^ ofBytes B <<< (8 * A.length) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft, testBit_ofBytes, testBit_ofBytes, testBit_ofBytes]
  simp only [List.getElem!_eq_getElem?_getD]
  by_cases h : i < 8 * A.length
  · rw [List.getElem?_append_left (by omega)]
    simp [show ¬ 8 * A.length ≤ i by omega]
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (show A.length ≤ i / 8 by omega),
      show (i - 8 * A.length) / 8 = i / 8 - A.length by omega, show (i - 8 * A.length) % 8 = i % 8 by omega]
    simp [show 8 * A.length ≤ i by omega]

theorem ofBytes_zeros (n : Nat) : ofBytes (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, ofBytes, ih]; rfl

theorem ofBytes_xorAt (S B : List Byte) (off : Nat) (h : off + B.length ≤ S.length) :
    ofBytes (xorAt S off B) = ofBytes S ^^^ ofBytes B <<< (8 * off) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft, testBit_ofBytes, testBit_ofBytes, testBit_ofBytes, xorAt]
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_mapIdx]
  by_cases hi : i / 8 < S.length
  · rw [List.getElem?_eq_getElem hi]
    by_cases hb : off ≤ i / 8 ∧ i / 8 < off + B.length
    · have e1 : (i - 8 * off) / 8 = i / 8 - off := by omega
      have e2 : (i - 8 * off) % 8 = i % 8 := by omega
      simp [hb, e1, e2, show 8 * off ≤ i by omega]
    · simp only [Option.map_some, Option.getD_some, hb, ite_false]
      by_cases ho : 8 * off ≤ i
      · rw [List.getElem?_eq_none (show B.length ≤ (i - 8 * off) / 8 by omega)]; simp
      · simp [ho]
  · rw [List.getElem?_eq_none (show S.length ≤ i / 8 by omega),
      List.getElem?_eq_none (show B.length ≤ (i - 8 * off) / 8 by omega)]
    simp

/-! ## The sponge, for a message shorter than its rate -/

/-- The state that `M`'s only block is absorbed into, before the permutation. -/
def start (R : Nat) (d : Byte) (M : List Byte) : Nat :=
  Nat.xor (Nat.xor (ofBytes M) (Nat.shiftLeft d.toNat (Nat.mul 8 M.length)))
    (Nat.shiftLeft 0x80 (Nat.mul 8 (Nat.sub R 1)))

/-- The state after absorbing `M`, and its packing. -/
theorem absorb_short (R : Nat) (d : Byte) (M : List Byte) (h : M.length < R) (hR : R ≤ 200) :
    (absorb R (List.replicate 200 0) (keccakPad R d M)).length = 200 ∧
      ofBytes (absorb R (List.replicate 200 0) (keccakPad R d M)) = perm (start R d M) := by
  have hp : (keccakPad R d M).length = R := by
    simp [keccakPad, xorAt, Nat.mod_eq_of_lt h]; omega
  have hb : blocks R (keccakPad R d M) = [keccakPad R d M] := by
    rw [blocks, ite_eq_left (by omega), List.take_of_length_le (by omega), List.drop_of_length_le (by omega),
      blocks, ite_eq_right (by simp; omega)]
  rw [absorb, hb, List.foldl_cons, List.foldl_nil]
  refine ⟨length_keccakF _, ?_⟩
  rw [← perm_ofBytes _ (by rw [xorAt, List.length_mapIdx, List.length_replicate]), ofBytes_xorAt _ _ _ (by simp; omega), ofBytes_zeros, keccakPad,
    ofBytes_xorAt _ _ _ (by simp [Nat.mod_eq_of_lt h]; omega), ofBytes_append, ofBytes, ofBytes_zeros,
    Nat.mod_eq_of_lt h, show M.length + (R - M.length) - 1 = R - 1 by omega]
  simp only [Nat.zero_xor, Nat.mul_zero, Nat.shiftLeft_zero, start]
  simp [ofBytes]

theorem squeeze_add (R n : Nat) (S : List Byte) (h : 0 < R) :
    squeeze R (R + n) S = squeeze R R S ++ squeeze R n (keccakF S) := by
  simp only [squeeze, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply, Nat.add_div_left _ h, Nat.add_mod_left, iterate]

theorem getElem?_toBytes (n s m : Nat) (h : m < n) : (toBytes n s)[m]? = some (BitVec.ofNat 8 (s >>> (8 * m))) := by
  induction n generalizing s m with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => rfl
    | succ m =>
      rw [toBytes, List.getElem?_cons_succ, ih _ _ (by omega)]
      change some (BitVec.ofNat 8 ((s >>> 8) >>> (8 * m))) = _
      rw [← Nat.shiftRight_add, show 8 + 8 * m = 8 * (m + 1) by omega]

theorem length_toBytes (n s : Nat) : (toBytes n s).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [toBytes, List.length_cons, ih]

theorem squeeze_first (R n : Nat) (S : List Byte) (h : n ≤ R) : squeeze R n S = toBytes n (ofBytes S) := by
  apply List.ext_getElem?
  intro m
  by_cases hm : m < n
  · rw [getElem?_toBytes _ _ _ hm, squeeze, List.getElem?_map, List.getElem?_range hm, Option.map_some,
      Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), iterate]
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_ofNat, Nat.testBit_shiftRight, testBit_ofBytes, show (8 * m + j) / 8 = m by omega,
      show (8 * m + j) % 8 = j by omega, BitVec.getLsbD]
    simp [hj]
  · rw [List.getElem?_eq_none (by simp [squeeze]; omega), List.getElem?_eq_none (by rw [length_toBytes]; omega)]

end rind.spec.packed
