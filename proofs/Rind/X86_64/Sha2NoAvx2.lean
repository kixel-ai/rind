module
public import Rind.Sha2Rounds
public import RindIsa.X86_64.Sha2
public import Std.Tactic.BVDecide
@[expose] public section

/-!
# SHA-2 without AVX2, round arithmetic and loop bounds

The scalar and vector schedules use different addition orders, and both
carry a xor b to form the next majority. In the scalar loop the last
addition to a crosses the back edge. The SIMD paths instead save a in
r14 and pre-add K in the vector unit. The equations below use the
instructions' groupings so they apply before the next round, including
when the pending addition is in the feed-forward.
-/

namespace rind.x86_64.sha2asm

open Rind.X86_64.Sha2 rind.spec

/-! ## The tables and the byte the loop reads -/

/-- The low or high doubleword of the little-endian table entry at
offset `4*i`, skipping the duplicate half of every 32-byte group. -/
def k256 (i : Nat) : BitVec 32 :=
  table256[4 * (i / 4) + i % 4 / 2]!.extractLsb' (32 * (i % 2)) 32

def k512 (i : Nat) : BitVec 64 := table512[4 * (i / 2) + i % 2]!

set_option maxHeartbeats 2000000 in
theorem constants256 : ∀ i : Fin 64, k256 i = sha256.K[i.val]! := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem constants512 : ∀ i : Fin 80, k512 i = fips512.K[i.val]! := by decide +kernel

/-- The scalar SHA-256 loop tests the next group's first constant at
byte 3. The two vector loops test byte 131 from one group earlier. -/
theorem more256 : ∀ i : Fin 3, ((k256 (32 + 16*i.val)).extractLsb' 24 8 != 0) =
    decide (i.val + 1 < 3) := by decide +kernel

/-- SHA-512 runs one more group of sixteen. -/
theorem more512 : ∀ i : Fin 4, ((k512 (32 + 16*i.val)).extractLsb' 56 8 != 0) =
    decide (i.val + 1 < 4) := by decide +kernel

/-! ## The rotates and the circular schedule -/

/-- Both big sigmas take three rotates with XORs in between. -/
def big {n : Nat} (x : BitVec n) (i j k : Nat) : BitVec n :=
  ((((x.rotateRight i) ^^^ x).rotateRight j) ^^^ x).rotateRight k

private theorem rotate_xor {n : Nat} (x y : BitVec n) (k : Nat) :
    (x ^^^ y).rotateRight k = x.rotateRight k ^^^ y.rotateRight k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
  split <;> rfl

private theorem rotate_twice {n : Nat} (x : BitVec n) (j k : Nat) (h : j+k < n) :
    (x.rotateRight j).rotateRight k = x.rotateRight (j+k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_rotateRight_of_lt (show k < n by omega),
    BitVec.getLsbD_rotateRight_of_lt (show j < n by omega), BitVec.getLsbD_rotateRight_of_lt h,
    hi, decide_true, Bool.true_and]
  split_ifs <;> (try simp (disch := omega) only [decide_eq_true, Bool.true_and]) <;>
    first | omega | exact congrArg _ (by omega)

theorem big0_256 (x : BitVec 32) : big x 9 11 2 = sha256.bigSigma0 x := by
  unfold big sha256.bigSigma0
  simp (disch := decide) only [rotate_xor, rotate_twice, Nat.reduceAdd]
  ac_rfl

theorem big1_256 (x : BitVec 32) : big x 14 5 6 = sha256.bigSigma1 x := by
  unfold big sha256.bigSigma1
  simp (disch := decide) only [rotate_xor, rotate_twice, Nat.reduceAdd]
  ac_rfl

theorem big0_512 (x : BitVec 64) : big x 5 6 28 = fips512.bigSigma0 x := by
  unfold big fips512.bigSigma0
  simp (disch := decide) only [rotate_xor, rotate_twice, Nat.reduceAdd]
  ac_rfl

theorem big1_512 (x : BitVec 64) : big x 23 4 14 = fips512.bigSigma1 x := by
  unfold big fips512.bigSigma1
  simp (disch := decide) only [rotate_xor, rotate_twice, Nat.reduceAdd]
  ac_rfl

def expand256 (a b c d : BitVec 32) : BitVec 32 :=
  let s0 := b >>> 3 ^^^ (b.rotateRight 11 ^^^ b).rotateRight 7
  let s1 := (d.rotateRight 2 ^^^ d).rotateRight 17 ^^^ d >>> 10
  s0 + c + a + s1

def expand512 (a b c d : BitVec 64) : BitVec 64 :=
  let s0 := b >>> 7 ^^^ (b.rotateRight 7 ^^^ b).rotateRight 1
  let s1 := (d.rotateRight 42 ^^^ d).rotateRight 19 ^^^ d >>> 6
  s0 + c + a + s1

theorem schedule256 (M : List (BitVec 32)) (hM : M.length = 16) (t : Nat) (ht : t < 48) :
    let W := sha256.schedule M
    expand256 W[t]! W[t+1]! W[t+9]! W[t+14]! = W[t+16]! := by
  intro W
  have s0 (x : BitVec 32) : x >>> 3 ^^^ (x.rotateRight 11 ^^^ x).rotateRight 7 =
      sha256.smallSigma0 x := by
    unfold sha256.smallSigma0
    simp (disch := decide) only [rotate_xor, rotate_twice, Nat.reduceAdd]
    ac_rfl
  have s1 (x : BitVec 32) : (x.rotateRight 2 ^^^ x).rotateRight 17 ^^^ x >>> 10 =
      sha256.smallSigma1 x := by
    unfold sha256.smallSigma1
    simp (disch := decide) only [rotate_xor, rotate_twice, Nat.reduceAdd]
    ac_rfl
  dsimp only [W, expand256]
  have order (a b c d : BitVec 32) : b + c + a + d = d + c + b + a := by ac_rfl
  rw [s0, s1, order, sha256_rounds.schedule_succ M hM t ht]

theorem schedule512 (M : List (BitVec 64)) (hM : M.length = 16) (t : Nat) (ht : t < 64) :
    let W := fips512.schedule M
    expand512 W[t]! W[t+1]! W[t+9]! W[t+14]! = W[t+16]! := by
  intro W
  have s0 (x : BitVec 64) : x >>> 7 ^^^ (x.rotateRight 7 ^^^ x).rotateRight 1 =
      fips512.smallSigma0 x := by
    unfold fips512.smallSigma0
    simp (disch := decide) only [rotate_xor, rotate_twice, Nat.reduceAdd]
    ac_rfl
  have s1 (x : BitVec 64) : (x.rotateRight 42 ^^^ x).rotateRight 19 ^^^ x >>> 6 =
      fips512.smallSigma1 x := by
    unfold fips512.smallSigma1
    simp (disch := decide) only [rotate_xor, rotate_twice, Nat.reduceAdd]
    ac_rfl
  dsimp only [W, expand512]
  have order (a b c d : BitVec 64) : b + c + a + d = d + c + b + a := by ac_rfl
  rw [s0, s1, order, sha512_rounds.schedule_succ M hM t ht]

/-! ## The two live outputs of one round -/

def choose {n : Nat} (e f g : BitVec n) := ((f ^^^ g) &&& e) ^^^ g

def majority {n : Nat} (a b c : BitVec n) := b ^^^ ((b ^^^ c) &&& (a ^^^ b))

theorem majority256 (a b c : BitVec 32) : majority a b c = maj a b c := by
  rw [majority, BitVec.and_comm, BitVec.xor_comm b, sha256_rounds.maj_eq]

theorem majority512 (a b c : BitVec 64) : majority a b c = fips512.maj a b c := by
  rw [majority, BitVec.and_comm, BitVec.xor_comm b, sha512_rounds.maj_eq]

open sha256_rounds in
theorem scalar256_round (a b c d e f g h : BitVec 32) (W : List (BitVec 32)) (t : Nat) :
    let x := W[t]! + h + choose e f g + k256 t + big e 14 5 6
    t < 64 → [majority a b c + x + big a 9 11 2, a, b, c, d + x, e, f, g] =
      sha256Round W [a,b,c,d,e,f,g,h] t := by
  intro x ht
  have hk : k256 t = sha256.K[t]! := constants256 ⟨t, ht⟩
  simp only [x, big0_256, big1_256, majority256, choose, ch_eq, hk,
    sha256Round, List.getElem!_cons_succ, List.getElem!_cons_zero, List.cons.injEq, and_true]
  constructor <;> ac_rfl

open sha256_rounds in
theorem vector_round (a b c d e f g h : BitVec 32) (W : List (BitVec 32)) (t : Nat) :
    let x := h + (W[t]! + k256 t) + choose e f g + big e 14 5 6
    t < 64 → [big a 9 11 2 + (x + majority a b c), a, b, c, d + x, e, f, g] =
      sha256Round W [a,b,c,d,e,f,g,h] t := by
  intro x ht
  have hk : k256 t = sha256.K[t]! := constants256 ⟨t, ht⟩
  simp only [x, big0_256, big1_256, majority256, choose, ch_eq, hk,
    sha256Round, List.getElem!_cons_succ, List.getElem!_cons_zero, List.cons.injEq, and_true]
  constructor <;> ac_rfl

open sha512_rounds in
theorem scalar512_round (a b c d e f g h : BitVec 64) (W : List (BitVec 64)) (t : Nat) :
    let x := W[t]! + h + choose e f g + k512 t + big e 23 4 14
    t < 80 → [majority a b c + x + big a 5 6 28, a, b, c, d + x, e, f, g] =
      sha512Round W [a,b,c,d,e,f,g,h] t := by
  intro x ht
  have hk : k512 t = fips512.K[t]! := constants512 ⟨t, ht⟩
  simp only [x, big0_512, big1_512, majority512, choose, ch_eq, hk,
    sha512Round, List.getElem!_cons_succ, List.getElem!_cons_zero, List.cons.injEq, and_true]
  constructor <;> ac_rfl

end rind.x86_64.sha2asm
