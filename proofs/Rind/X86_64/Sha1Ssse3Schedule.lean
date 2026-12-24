module
public import Rind.HolSha1
public import VerifiedGarbage.TCB.X86_64.Sse
import Rind.X86_64.Sha2Schedule
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.X86_64.Avx
@[expose] public section

/-!
# SHA-1's message schedule, four words at a time

aws-lc's SSSE3 and AVX routines compute W[16] to W[31] by FIPS 180-4's own
recurrence. The top word of a group needs the group's lowest, so the vector
sum omits it and its share is added afterwards, rotated twice. From W[32] the
recurrence unrolled once, `W[t] = (W[t-6] ^ W[t-16] ^ W[t-28] ^ W[t-32]) <<< 2`,
needs no word of its own group.
-/

namespace rind.x86_64.sha1ssse3

open VG.X86_64 rind.spec.holSha1

local notation "Q" => ofDwords

/-- Words `4q` to `4q + 3` of the message `M`'s schedule. -/
def quad (M : List (BitVec 32)) (q : Nat) : BitVec 128 :=
  Q (msgSchedule M (4 * q)) (msgSchedule M (4 * q + 1)) (msgSchedule M (4 * q + 2)) (msgSchedule M (4 * q + 3))

/-- The upper half of `a` below the lower half of `b`. -/
def straddle (a b : BitVec 128) : BitVec 128 := XBinOp.eval .punpcklqdq (shufDwords a 238) b

/-- The instructions that compute group `j + 4`, below 32 words, from groups `j` to `j + 3`. -/
def expand (a b c d : BitVec 128) : BitVec 128 :=
  let n := straddle a b ^^^ a ^^^ (XShiftOp.eval .psrldq d 4 ^^^ c)
  let low := XShiftOp.eval .pslldq n 12
  XBinOp.eval .por (XBinOp.eval .paddd n n) (XShiftOp.eval .psrld n 31) ^^^ XShiftOp.eval .psrld low 30 ^^^
    XShiftOp.eval .pslld low 2

/-- The instructions that compute group `j + 8`, from 32 words, given groups `j` and `j + 4` combined. -/
def extend (ae b g h : BitVec 128) : BitVec 128 :=
  let n := ae ^^^ b ^^^ straddle g h
  XBinOp.eval .por (XShiftOp.eval .pslld n 2) (XShiftOp.eval .psrld n 30)

/-! ## Rotations -/

theorem rotl_xor (x y : BitVec 32) (n : Nat) : (x ^^^ y).rotateLeft n = x.rotateLeft n ^^^ y.rotateLeft n := by
  ext i hi
  simp only [BitVec.getElem_rotateLeft, BitVec.getElem_xor]
  split <;> rfl

theorem rotl_rotl (x : BitVec 32) (a b : Nat) (h : a + b < 32) :
    (x.rotateLeft a).rotateLeft b = x.rotateLeft (a + b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show a < 32 by omega),
    Nat.mod_eq_of_lt (show b < 32 by omega), hi, decide_true, Bool.true_and]
  split_ifs <;> first | omega | (congr 1; omega) | (simp (disch := omega) only [decide_eq_true, Bool.true_and]; congr 1; omega)

theorem rotl_shifts (x : BitVec 32) (n : Nat) (h : n < 32) : x <<< n ||| x >>> (32 - n) = x.rotateLeft n := by
  rw [BitVec.rotateLeft_def, Nat.mod_eq_of_lt h]

theorem double (x : BitVec 32) : x + x = x <<< 1 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reducePow]
  omega

/-- The lowest word's share of the top one. -/
theorem top (x : BitVec 32) :
    x >>> (30 : BitVec 8).toNat ^^^ x <<< (2 : BitVec 8).toNat = (x.rotateLeft 1).rotateLeft 1 := by
  rw [rotl_rotl _ 1 1 (by decide)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_rotateLeft]
  change (x >>> 30 ^^^ x <<< 2).getLsbD i = _
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, Nat.reduceMod,
    Nat.reduceAdd, Nat.reduceSub, hi, decide_true, Bool.true_and]
  by_cases h : i < 2
  · simp [h]
  · simp [h, BitVec.getLsbD_of_ge x (30 + i) (by omega)]

/-! ## Lanes -/

theorem straddle_eq (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 32) :
    straddle (Q a0 a1 a2 a3) (Q b0 b1 b2 b3) = Q a2 a3 b0 b1 := by
  unfold straddle
  rw [punpcklqdq_eq, show shufDwords (Q a0 a1 a2 a3) 238 = Q a2 a3 a2 a3 by
    change Q (dword _ 2) (dword _ 3) (dword _ 2) (dword _ 3) = _
    simp only [dword_ofDwords_2, dword_ofDwords_3]]
  simp only [dword_ofDwords_0, dword_ofDwords_1]

theorem down_eq (a b c d : BitVec 32) : XShiftOp.eval .psrldq (Q a b c d) 4 = Q b c d 0 := by
  change Q a b c d >>> 32 = _
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, getLsbD_ofDwords, BitVec.getLsbD_zero]
  split_ifs <;> first
    | omega
    | exact congrArg d.getLsbD (by omega)
    | exact congrArg c.getLsbD (by omega)
    | exact congrArg b.getLsbD (by omega)
    | (rw [BitVec.getLsbD_of_ge d _ (by omega)]; simp)

theorem up_eq (a b c d : BitVec 32) : XShiftOp.eval .pslldq (Q a b c d) 12 = Q 0 0 0 a := by
  change Q a b c d <<< 96 = _
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, getLsbD_ofDwords, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  by_cases h : i < 96
  · simp only [h, decide_true, Bool.not_true, Bool.false_and]
    split_ifs <;> first | omega | simp
  · simp only [h, decide_false, Bool.not_false, Bool.true_and]
    split_ifs <;> first | omega | exact congrArg _ (by omega)

theorem xor_Q (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 32) :
    Q a0 a1 a2 a3 ^^^ Q b0 b1 b2 b3 = Q (a0 ^^^ b0) (a1 ^^^ b1) (a2 ^^^ b2) (a3 ^^^ b3) := by
  apply ext_dword <;> simp only [sha2asm.dword_xor, dword_ofDwords_0, dword_ofDwords_1, dword_ofDwords_2,
    dword_ofDwords_3]

theorem por_Q (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 32) :
    XBinOp.eval .por (Q a0 a1 a2 a3) (Q b0 b1 b2 b3) = Q (a0 ||| b0) (a1 ||| b1) (a2 ||| b2) (a3 ||| b3) := by
  apply ext_dword <;> simp only [dword_por, dword_ofDwords_0, dword_ofDwords_1, dword_ofDwords_2,
    dword_ofDwords_3]

theorem pslld_Q (a b c d : BitVec 32) (n : BitVec 8) (h : n.toNat < 32) :
    XShiftOp.eval .pslld (Q a b c d) n = Q (a <<< n.toNat) (b <<< n.toNat) (c <<< n.toNat) (d <<< n.toNat) := by
  apply ext_dword <;> rw [dword_pslld _ n h (by decide)] <;> simp only [dword_ofDwords_0, dword_ofDwords_1,
    dword_ofDwords_2, dword_ofDwords_3]

theorem psrld_Q (a b c d : BitVec 32) (n : BitVec 8) (h : n.toNat < 32) :
    XShiftOp.eval .psrld (Q a b c d) n = Q (a >>> n.toNat) (b >>> n.toNat) (c >>> n.toNat) (d >>> n.toNat) := by
  apply ext_dword <;> rw [dword_psrld _ n h (by decide)] <;> simp only [dword_ofDwords_0, dword_ofDwords_1,
    dword_ofDwords_2, dword_ofDwords_3]

/-! ## The two recurrences -/

theorem expand_eq (M : List (BitVec 32)) (j : Nat) :
    expand (quad M j) (quad M (j + 1)) (quad M (j + 2)) (quad M (j + 3)) = quad M (j + 4) := by
  have h0 := msgSchedule_add16 M (4 * j)
  have h1 := msgSchedule_add16 M (4 * j + 1)
  have h2 := msgSchedule_add16 M (4 * j + 2)
  have h3 := msgSchedule_add16 M (4 * j + 3)
  simp only [expand, quad, straddle_eq, down_eq, xor_Q, up_eq, sha2asm.paddd_Q, double, por_Q,
    pslld_Q _ _ _ _ 2 (by decide), psrld_Q _ _ _ _ 30 (by decide), psrld_Q _ _ _ _ 31 (by decide),
    show (31 : BitVec 8).toNat = 32 - 1 from rfl, rotl_shifts _ 1 (by decide),
    show 4 * (j + 1) = 4 * j + 4 by omega, show 4 * (j + 2) = 4 * j + 8 by omega,
    show 4 * (j + 3) = 4 * j + 12 by omega, show 4 * (j + 4) = 4 * j + 16 by omega,
    Nat.add_assoc, Nat.reduceAdd] at h0 h1 h2 h3 ⊢
  have z2 : (0 : BitVec 32) <<< (2 : BitVec 8).toNat = 0 := by decide
  have z30 : (0 : BitVec 32) >>> (30 : BitVec 8).toNat = 0 := by decide
  have x0 : ∀ a : BitVec 32, a ^^^ 0 = a := fun _ => BitVec.xor_zero
  have x0' : ∀ a : BitVec 32, 0 ^^^ a = a := fun _ => BitVec.zero_xor
  simp only [z2, z30, x0, x0']
  congr 1
  · rw [h0]; congr 1; ac_rfl
  · rw [h1]; congr 1; ac_rfl
  · rw [h2]; congr 1; ac_rfl
  · rw [h3, h0, BitVec.xor_assoc, top, ← rotl_xor]
    have low : msgSchedule M (4 * j + 2) ^^^ msgSchedule M (4 * j) ^^^
        (msgSchedule M (4 * j + 13) ^^^ msgSchedule M (4 * j + 8)) =
        msgSchedule M (4 * j + 13) ^^^ msgSchedule M (4 * j + 8) ^^^ msgSchedule M (4 * j + 2) ^^^
          msgSchedule M (4 * j) := by ac_rfl
    rw [low]
    congr 1
    ac_rfl

/-- The recurrence unrolled once: the words it reads twice cancel. -/
theorem unrolled (M : List (BitVec 32)) (t : Nat) :
    msgSchedule M (t + 32) = (msgSchedule M t ^^^ msgSchedule M (t + 16) ^^^ msgSchedule M (t + 4) ^^^
      msgSchedule M (t + 26)).rotateLeft 2 := by
  have r (i : Nat) := msgSchedule_add16 M (t + i)
  have h0 := r 0
  have h2 := r 2
  have h8 := r 8
  have h13 := r 13
  have h16 := r 16
  simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero] at h0 h2 h8 h13 h16
  have e : msgSchedule M (t + 32) =
      ((msgSchedule M (t + 26) ^^^ msgSchedule M (t + 21) ^^^ msgSchedule M (t + 15) ^^^ msgSchedule M (t + 13)).rotateLeft 1 ^^^
       (msgSchedule M (t + 21) ^^^ msgSchedule M (t + 16) ^^^ msgSchedule M (t + 10) ^^^ msgSchedule M (t + 8)).rotateLeft 1 ^^^
       (msgSchedule M (t + 15) ^^^ msgSchedule M (t + 10) ^^^ msgSchedule M (t + 4) ^^^ msgSchedule M (t + 2)).rotateLeft 1 ^^^
       (msgSchedule M (t + 13) ^^^ msgSchedule M (t + 8) ^^^ msgSchedule M (t + 2) ^^^ msgSchedule M t).rotateLeft 1).rotateLeft 1 := by
    rw [← h13, ← h8, ← h2, ← h0, h16]
  rw [e, ← rotl_xor, ← rotl_xor, ← rotl_xor, rotl_rotl _ 1 1 (by decide)]
  congr 1
  generalize msgSchedule M (t + 15) = a
  generalize msgSchedule M (t + 21) = b
  generalize msgSchedule M (t + 13) = c
  generalize msgSchedule M (t + 10) = d
  generalize msgSchedule M (t + 8) = e
  generalize msgSchedule M (t + 2) = f
  have cancel (x y : BitVec 32) : x ^^^ (x ^^^ y) = y := by
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  have left (x y z : BitVec 32) : x ^^^ (y ^^^ z) = y ^^^ (x ^^^ z) := by ac_rfl
  simp only [BitVec.xor_assoc, left, BitVec.xor_comm, cancel]

theorem extend_eq (M : List (BitVec 32)) (j : Nat) :
    extend (quad M j ^^^ quad M (j + 4)) (quad M (j + 1)) (quad M (j + 6)) (quad M (j + 7)) = quad M (j + 8) := by
  have h0 := unrolled M (4 * j)
  have h1 := unrolled M (4 * j + 1)
  have h2 := unrolled M (4 * j + 2)
  have h3 := unrolled M (4 * j + 3)
  simp only [extend, quad, straddle_eq, xor_Q, por_Q,
    pslld_Q _ _ _ _ 2 (by decide), psrld_Q _ _ _ _ 30 (by decide),
    show (30 : BitVec 8).toNat = 32 - 2 from rfl, show (2 : BitVec 8).toNat = 2 from rfl,
    rotl_shifts _ 2 (by decide), show 4 * (j + 1) = 4 * j + 4 by omega,
    show 4 * (j + 4) = 4 * j + 16 by omega, show 4 * (j + 6) = 4 * j + 24 by omega,
    show 4 * (j + 7) = 4 * j + 28 by omega, show 4 * (j + 8) = 4 * j + 32 by omega,
    Nat.add_assoc, Nat.reduceAdd] at h0 h1 h2 h3 ⊢
  rw [h0, h1, h2, h3]

end rind.x86_64.sha1ssse3
