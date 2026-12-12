module
public import Rind.X86_64.Sha2NoAvx2
public import Rind.X86_64.ChaCha20Poly1305Lanes
@[expose] public section

/-!
# SHA-256's four-word message schedule

SSSE3 and AVX compute the two small sigmas by the same shifts. The
64-bit shifts rotate two duplicated words at once. Only the low word
of each pair survives. SSSE3 selects these by PSHUFD and a byte shift,
AVX by VPSHUFB with one of the two trailing masks in K256.
-/

namespace rind.x86_64.sha2asm

open VG.X86_64 rind.spec Rind.X86_64.Sha2 chacha20poly1305asm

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
  simp only [XBinOp.eval, ofBytes, byte, swapMask, ofDwords, bswap32]
  bv_decide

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

set_option maxHeartbeats 1500000

theorem sigma0_eq (a b c d : BitVec 32) :
    sigma0 (Q a b c d) =
      Q (sha256.smallSigma0 a) (sha256.smallSigma0 b) (sha256.smallSigma0 c) (sha256.smallSigma0 d) := by
  simp only [sigma0, XShiftOp.eval, ofDwords, dword, sha256.smallSigma0]
  bv_decide

/-- The low words of the two qword shifts are the only parts used.
Split off the shuffles before expanding the bitwise expressions. -/
theorem low_pair (avx : Bool) (x : BitVec 128) :
    lowPair avx x = Q (dword x 0) (dword x 2) 0 0 := by
  cases avx
  · change shufDwords x 128 >>> 64 = _
    simp only [shufDwords, ofDwords, dword]
    bv_decide
  · simp only [lowPair, ↓reduceIte, XBinOp.eval, ofBytes, byte, loMask, ofDwords, dword]
    bv_decide

theorem high_pair (avx : Bool) (x : BitVec 128) :
    highPair avx x = Q 0 0 (dword x 0) (dword x 2) := by
  cases avx
  · change shufDwords x 8 <<< 64 = _
    simp only [shufDwords, ofDwords, dword]
    bv_decide
  · simp only [highPair, ↓reduceIte, XBinOp.eval, ofBytes, byte, hiMask, ofDwords, dword]
    bv_decide

/-- The remaining lane identity for the two quadword shifts. It is an
explicit premise of the schedule result. -/
def PairSigma : Prop :=
  ∀ a b : BitVec 32, dword (sigma1 (Q a a b b)) 0 = sha256.smallSigma1 a ∧
    dword (sigma1 (Q a a b b)) 2 = sha256.smallSigma1 b

theorem low_eq (pair : PairSigma) (avx : Bool) (a b c d : BitVec 32) :
    lowPair avx (sigma1 (shufDwords (Q a b c d) 250)) =
      Q (sha256.smallSigma1 c) (sha256.smallSigma1 d) 0 0 := by
  rw [low_pair, show shufDwords (Q a b c d) 250 = Q c c d d by
    simp only [shufDwords, ofDwords, dword]; bv_decide,
    (pair c d).1, (pair c d).2]

theorem high_eq (pair : PairSigma) (avx : Bool) (a b c d : BitVec 32) :
    highPair avx (sigma1 (shufDwords (Q a b c d) 80)) =
      Q 0 0 (sha256.smallSigma1 a) (sha256.smallSigma1 b) := by
  rw [high_pair, show shufDwords (Q a b c d) 80 = Q a a b b by
    simp only [shufDwords, ofDwords, dword]; bv_decide,
    (pair a b).1, (pair a b).2]

theorem align_eq (a b c d e f g h : BitVec 32) :
    alignRight (Q e f g h) (Q a b c d) 4 = Q b c d e := by
  simp only [alignRight, ofDwords]
  bv_decide

/-- The four lanes in the update of xmm0, before adding the constants. -/
def update (avx : Bool) (a b c d : BitVec 128) : BitVec 128 :=
  let base := add4 (add4 a (alignRight d c 4)) (sigma0 (alignRight b a 4))
  let left := add4 base (lowPair avx (sigma1 (shufDwords d 250)))
  add4 left (highPair avx (sigma1 (shufDwords left 80)))

def quad (W : List (BitVec 32)) (t : Nat) : BitVec 128 := Q W[t]! W[t+1]! W[t+2]! W[t+3]!

/-- Given the two-word identity, the first two new words feed the other
two as in FIPS 180-4 section 6.2.2, even on the last group of a pass. -/
theorem update_eq (pair : PairSigma) (avx : Bool) (M : List (BitVec 32)) (hM : M.length = 16) (t : Nat) (ht : t + 3 < 48) :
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
  simp only [quad, update, align_eq, sigma0_eq, low_eq pair, high_eq pair, paddd_W,
    show ∀ a : BitVec 32, a + 0 = a from BitVec.add_zero,
    Nat.add_assoc, Nat.reduceAdd] at h0 h1 h2 h3 ⊢
  rw [h0, h1, h2, h3]

end rind.x86_64.sha2asm
