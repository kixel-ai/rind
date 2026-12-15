module
public import Rind.X86_64.Sha2NoAvx2
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.X86_64.Avx
@[expose] public section

/-!
# SHA-256's four-word message schedule

SSSE3 and AVX compute the two small sigmas by the same shifts. The
64-bit shifts rotate two duplicated words at once. Only the low word
of each pair survives. SSSE3 selects these by PSHUFD and a byte shift,
AVX by VPSHUFB with one of the two trailing masks in K256.
-/

namespace rind.x86_64.sha2asm

open VG.X86_64 rind.spec Rind.X86_64.Sha2

local notation "Q" => ofDwords
local notation "add4" => XBinOp.eval XBinOp.paddd
local notation "shr" => XShiftOp.eval XShiftOp.psrld
local notation "shl" => XShiftOp.eval XShiftOp.pslld
local notation "shr64" => XShiftOp.eval XShiftOp.psrlq

/-- Four LSB-first words from a vector of four big-endian message words. -/
def swapMask : BitVec 128 := 0x0c0d0e0f08090a0b0405060700010203
def loMask : BitVec 128 := 0xffffffffffffffff0b0a090803020100
def hiMask : BitVec 128 := 0x0b0a090803020100ffffffffffffffff

theorem masks : table256[65]! ++ table256[64]! = swapMask ∧
    table256[69]! ++ table256[68]! = loMask ∧
    table256[73]! ++ table256[72]! = hiMask := by decide +kernel

theorem swap_words (a b c d : BitVec 32) :
    XBinOp.eval .pshufb (Q a b c d) swapMask = Q (bswap32 a) (bswap32 b) (bswap32 c) (bswap32 d) := by
  have h := pshufb_bswap (Q a b c d)
  simp at h
  exact h

def sigma0 (x : BitVec 128) : BitVec 128 :=
  let a := shr x 7
  let b := shl x 14
  shr x 3 ^^^ a ^^^ b ^^^ shr a 11 ^^^ shl b 11

def sigma1 (x : BitVec 128) : BitVec 128 :=
  let a := shr64 x 17
  shr x 10 ^^^ a ^^^ shr64 a 2

def lowPair (avx : Bool) (x : BitVec 128) : BitVec 128 :=
  if avx then XBinOp.eval .pshufb x loMask
  else XShiftOp.eval XShiftOp.psrldq (shufDwords x 128) 8

def highPair (avx : Bool) (x : BitVec 128) : BitVec 128 :=
  if avx then XBinOp.eval .pshufb x hiMask
  else XShiftOp.eval XShiftOp.pslldq (shufDwords x 8) 8

/-! ## Projections onto doublewords and quadwords -/

theorem paddd_Q (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 32) :
    add4 (Q a0 a1 a2 a3) (Q b0 b1 b2 b3) = Q (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) := by
  simp only [XBinOp.eval, dword_ofDwords_0, dword_ofDwords_1, dword_ofDwords_2, dword_ofDwords_3]

theorem dword_xor (a b : BitVec 128) (i : Nat) : dword (a ^^^ b) i = dword a i ^^^ dword b i :=
  dword_pxor a b i

theorem psrlq_eval (x : BitVec 128) (n : BitVec 8) (hn : n.toNat < 64) :
    shr64 x n = (qword x 1 >>> n.toNat) ++ (qword x 0 >>> n.toNat) := by
  change (if 63 < n.toNat then 0 else _) = _
  simp only [show ¬ 63 < n.toNat by omega, ite_false]

theorem qword_append_0 (h l : BitVec 64) : qword (h ++ l) 0 = l := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [qword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.mul_zero, Nat.zero_add,
    hi, decide_true, Bool.true_and, ite_true]

theorem qword_append_1 (h l : BitVec 64) : qword (h ++ l) 1 = h := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [qword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.mul_one, hi, decide_true,
    Bool.true_and, show ¬ 64 + i < 64 by omega, ite_false, Nat.add_sub_cancel_left]

theorem qword_psrlq (x : BitVec 128) (n : BitVec 8) (hn : n.toNat < 64) {k : Nat} (hk : k < 2) :
    qword (shr64 x n) k = qword x k >>> n.toNat := by
  rw [psrlq_eval x n hn]
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact qword_append_0 _ _
  · exact qword_append_1 _ _

theorem dword_eq_qword_lo (x : BitVec 128) (k : Nat) : dword x (2 * k) = (qword x k).extractLsb' 0 32 := by
  rw [qword, extract_extract _ _ _ _ _ (by omega), dword, Nat.add_zero, ← Nat.mul_assoc]

theorem qword_ofDwords_0 (a b c d : BitVec 32) : qword (Q a b c d) 0 = b ++ a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [qword, ofDwords, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true,
    Bool.true_and, Nat.mul_zero, Nat.zero_add, show i - 32 < 32 by omega, ite_true]

theorem qword_ofDwords_1 (a b c d : BitVec 32) : qword (Q a b c d) 1 = d ++ c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [qword, ofDwords, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true,
    Bool.true_and, Nat.mul_one, show ¬ 64 + i < 32 by omega, show ¬ 64 + i - 32 < 32 by omega,
    show 64 + i - 32 - 32 = i by omega, ite_false]

/-! ## The small sigmas, lane by lane -/

theorem sigma0_eq (a b c d : BitVec 32) :
    sigma0 (Q a b c d) =
      Q (sha256.smallSigma0 a) (sha256.smallSigma0 b) (sha256.smallSigma0 c) (sha256.smallSigma0 d) := by
  have lane (w : BitVec 32) : w >>> 3 ^^^ w >>> 7 ^^^ w <<< 14 ^^^ w >>> 7 >>> 11 ^^^ w <<< 14 <<< 11 =
      sha256.smallSigma0 w := by
    have rot (k : Nat) (hk : k < 32) : w.rotateRight k = w >>> k ^^^ w <<< (32-k) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_rotateRight_of_lt hk, BitVec.getLsbD_xor,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
      split
      · rename_i lt; simp [lt]
      · rename_i ge; simp [ge, hi, BitVec.getLsbD_of_ge w _ (show 32 ≤ k+i by omega)]
    rw [sha256.smallSigma0, rot 7 (by decide), rot 18 (by decide),
      ← BitVec.shiftRight_add, ← BitVec.shiftLeft_add]
    simp only [Nat.reduceAdd, Nat.reduceSub]
    have order (a b c d e : BitVec 32) : a ^^^ b ^^^ c ^^^ d ^^^ e =
        (b ^^^ e) ^^^ (d ^^^ c) ^^^ a := by ac_rfl
    exact order _ _ _ _ _
  have h {i : Nat} (hi : i < 4) : dword (sigma0 (Q a b c d)) i =
      sha256.smallSigma0 (dword (Q a b c d) i) := by
    rw [← lane]
    simp (disch := first | decide | omega) only [sigma0, dword_xor, dword_psrld, dword_pslld]
    rfl
  apply ext_dword
  · rw [h (i := 0) (by decide), dword_ofDwords_0, dword_ofDwords_0]
  · rw [h (i := 1) (by decide), dword_ofDwords_1, dword_ofDwords_1]
  · rw [h (i := 2) (by decide), dword_ofDwords_2, dword_ofDwords_2]
  · rw [h (i := 3) (by decide), dword_ofDwords_3, dword_ofDwords_3]

/-- A 64-bit shift of a duplicated word, cut to its low half, rotates it. -/
theorem dup_ushiftRight (w : BitVec 32) {n : Nat} (hn : n < 32) :
    ((w ++ w) >>> n).extractLsb' 0 32 = w.rotateRight n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
    BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt hn, hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases h : i < 32 - n
  · simp [h, show n + i < 32 by omega]
  · simp [h, show ¬ n + i < 32 by omega, show n + i - 32 = i - (32 - n) by omega]

theorem smallSigma1_dup (w : BitVec 32) :
    w >>> 10 ^^^ ((w ++ w) >>> 17).extractLsb' 0 32 ^^^ ((w ++ w) >>> 17 >>> 2).extractLsb' 0 32 =
      sha256.smallSigma1 w := by
  rw [← BitVec.shiftRight_add, dup_ushiftRight w (by decide), dup_ushiftRight w (by decide),
    sha256.smallSigma1]
  ac_rfl

/-- An even doubleword of `sigma1` takes its two rotates from the quadword holding it. -/
theorem dword_sigma1_even (x : BitVec 128) {k : Nat} (hk : k < 2) :
    dword (sigma1 x) (2 * k) = dword x (2 * k) >>> 10 ^^^ (qword x k >>> 17).extractLsb' 0 32 ^^^
      (qword x k >>> 17 >>> 2).extractLsb' 0 32 := by
  simp only [sigma1, dword_xor]
  rw [dword_psrld _ 10 (by decide) (by omega), dword_eq_qword_lo (shr64 x 17),
    dword_eq_qword_lo (shr64 (shr64 x 17) 2), qword_psrlq _ 2 (by decide) hk,
    qword_psrlq _ 17 (by decide) hk]
  rfl

/-- The low word of each duplicated pair is FIPS 180-4's σ1 of that word. -/
theorem pair_sigma (a b : BitVec 32) : dword (sigma1 (Q a a b b)) 0 = sha256.smallSigma1 a ∧
    dword (sigma1 (Q a a b b)) 2 = sha256.smallSigma1 b := by
  have h0 := dword_sigma1_even (Q a a b b) (k := 0) (by decide)
  have h1 := dword_sigma1_even (Q a a b b) (k := 1) (by decide)
  rw [qword_ofDwords_0, Nat.mul_zero, dword_ofDwords_0, smallSigma1_dup] at h0
  rw [qword_ofDwords_1, Nat.mul_one, dword_ofDwords_2, smallSigma1_dup] at h1
  exact ⟨h0, h1⟩

/-- The masks select whole doublewords, or zero all four bytes of a lane. -/
private def selectBytes (x : BitVec 128) (f : Nat → Option Nat) (j : Nat) : BitVec 8 :=
  match f (j/4) with
  | none => 0
  | some i => byte x (4*i+j%4)

private theorem select_lane (x : BitVec 128) (f : Nat → Option Nat) {i : Nat} (hi : i < 4) :
    dword (ofBytes (selectBytes x f)) i = ((f i).map (dword x)).getD 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [getLsbD_dword_ofBytes _ hi hj, selectBytes, show (4*i+j/8)/4 = i by omega]
  cases f i with
  | none => simp
  | some k =>
    simp only [Option.map_some, Option.getD_some, getLsbD_dword, byte, BitVec.getLsbD_extractLsb',
      decide_eq_true hj, decide_eq_true (show j%8 < 8 by omega), Bool.true_and]
    congr 1; omega

private def pick (i : Nat) := if i < 2 then some (2*i) else none

theorem low_pair (avx : Bool) (x : BitVec 128) :
    lowPair avx x = Q (dword x 0) (dword x 2) 0 0 := by
  cases avx
  · change Q _ _ (dword x 0) (dword x 2) >>> 64 = _
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases h : 64 ≤ i
    · rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_of_ge _ (64+i) (by omega)]
      simp [getLsbD_ofDwords, show ¬ i < 32 by omega, show ¬ i-32 < 32 by omega]
    simp only [BitVec.getLsbD_ushiftRight, getLsbD_ofDwords]
    split_ifs <;> first | omega | exact congrArg _ (by omega)
  · have eq : lowPair true x = ofBytes (selectBytes x pick) := by
      simp only [lowPair, ↓reduceIte, XBinOp.eval, ofBytes]; rfl
    rw [eq]
    apply ext_dword <;> rw [select_lane _ _ (by decide)] <;> simp <;> rfl

theorem high_pair (avx : Bool) (x : BitVec 128) :
    highPair avx x = Q 0 0 (dword x 0) (dword x 2) := by
  cases avx
  · change Q (dword x 0) (dword x 2) _ _ <<< 64 = _
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_shiftLeft, getLsbD_ofDwords, hi, decide_true, Bool.true_and]
    by_cases h : i < 64
    · simp [h, show i-32 < 32 by omega]
    simp only [h, decide_false, Bool.not_false, Bool.true_and]
    split_ifs <;> first | omega | exact congrArg _ (by omega)
  · let f := fun i => if i < 2 then none else pick (i-2)
    have eq : highPair true x = ofBytes (selectBytes x f) := by
      simp only [highPair, ↓reduceIte, XBinOp.eval, ofBytes]; rfl
    rw [eq]
    apply ext_dword <;> rw [select_lane _ _ (by decide)] <;> simp <;> rfl

theorem low_eq (avx : Bool) (a b c d : BitVec 32) :
    lowPair avx (sigma1 (shufDwords (Q a b c d) 250)) =
      Q (sha256.smallSigma1 c) (sha256.smallSigma1 d) 0 0 := by
  rw [low_pair, show shufDwords (Q a b c d) 250 = Q c c d d by
    change Q (dword _ 2) (dword _ 2) (dword _ 3) (dword _ 3) = _
    simp,
    (pair_sigma c d).1, (pair_sigma c d).2]

theorem high_eq (avx : Bool) (a b c d : BitVec 32) :
    highPair avx (sigma1 (shufDwords (Q a b c d) 80)) =
      Q 0 0 (sha256.smallSigma1 a) (sha256.smallSigma1 b) := by
  rw [high_pair, show shufDwords (Q a b c d) 80 = Q a a b b by
    change Q (dword _ 0) (dword _ 0) (dword _ 1) (dword _ 1) = _
    simp,
    (pair_sigma a b).1, (pair_sigma a b).2]

theorem align_eq (a b c d e f g h : BitVec 32) :
    alignRight (Q e f g h) (Q a b c d) 4 = Q b c d e := by
  rw [alignRight_4]; simp

/-- The four lanes in the update of xmm0, before adding the constants. -/
def update (avx : Bool) (a b c d : BitVec 128) : BitVec 128 :=
  let base := add4 (add4 a (alignRight d c 4)) (sigma0 (alignRight b a 4))
  let left := add4 base (lowPair avx (sigma1 (shufDwords d 250)))
  add4 left (highPair avx (sigma1 (shufDwords left 80)))

def quad (W : List (BitVec 32)) (t : Nat) : BitVec 128 := Q W[t]! W[t+1]! W[t+2]! W[t+3]!

/-- The first two new words feed the other two as in FIPS 180-4
section 6.2.2, even on the last group of a pass. -/
theorem update_eq (avx : Bool) (M : List (BitVec 32)) (hM : M.length = 16) (t : Nat) (ht : t + 3 < 48) :
    let W := sha256.schedule M
    update avx (quad W t) (quad W (t+4)) (quad W (t+8)) (quad W (t+12)) = quad W (t+16) := by
  intro W
  have word (i : Nat) (hi : i < 48) :
      W[i]! + W[i+9]! + sha256.smallSigma0 W[i+1]! + sha256.smallSigma1 W[i+14]! = W[i+16]! := by
    have order (a b c d : BitVec 32) : a + c + b + d = d + c + b + a := by ac_rfl
    rw [order]
    exact (sha256_rounds.schedule_succ M hM i hi).symm
  have h0 := word t (by omega)
  have h1 := word (t+1) (by omega)
  have h2 := word (t+2) (by omega)
  have h3 := word (t+3) ht
  simp only [quad, update, align_eq, sigma0_eq, low_eq, high_eq, paddd_Q,
    show ∀ a : BitVec 32, a + 0 = a from BitVec.add_zero,
    Nat.add_assoc, Nat.reduceAdd] at h0 h1 h2 h3 ⊢
  rw [h0, h1, h2, h3]

end rind.x86_64.sha2asm
