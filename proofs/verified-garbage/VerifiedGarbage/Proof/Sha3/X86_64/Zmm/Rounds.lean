module

public import VerifiedGarbage.Proof.Sha3.Spec
public import VerifiedGarbage.Impl.Sha3.X86_64.Zmm
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Sha3.Lanes
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.Framework.X86_64.Steps
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Lit

/-!
# Keccak-f[1600] on x86-64 with AVX-512: each round of a block

Where each round of a block finds the lanes of its input (`layout k`: lane
`i` in quadword `j` of `zmm r` for `(layout k)[i] = (r, j)`), and the check
that round `k`'s code, run on terms (`absRun`) from those of its input
(`initAS`), leaves round `k`'s output (`spec`, below)
where round `k + 1` finds its input, and the constants kept in registers
(`pinned`) where they were (`roundOk`).
-/

-- separate module: its proofs of the rounds are most of the permutation's build,
-- which `Permute`'s changes then do not check again.

@[expose] public section

/-!
## Keccak-f[1600]: the lanes of a round as terms

A lane a round computes, as a term in the lanes `A` of its input (`Val`): an
XOR of input lanes rotated (`lin`, each a number `64 i + k` for lane `i`
rotated left by `k`), of `¬b ∧ c` for such XORs `b` and `c` (`ands`), and of
the round constant (`rc`). The operations on terms (`xorL`, `Val.xor`,
`Val.rot`, `Val.chi`) keep `lin` sorted with no number twice, so that two
terms computed in different orders are equal as data when the XORs they
denote have the same lanes; each comes with what it denotes (`Val.den`).

`spec x y` is lane `(x, y)` of the round's output (`Proof.Sha3.out`) as a
term (`spec_den`). An implementation proves its round by computing the term
of each lane it writes and comparing it with `spec` (`Proof/Sha3/X86_64/Zmm`).
-/


namespace VG.Proof.Sha3.Zmm

open VG.Spec.Sha3 (Lane)
open VG.Impl.Sha3 (rhoOff piSrc)

abbrev KState := Spec.Sha3.State

/-! ## Rotations -/

theorem rotateLeft_rotateLeft (x : Lane) (a b : Nat) :
    (x.rotateLeft a).rotateLeft b = x.rotateLeft ((a + b) % 64) := by
  ext i hi
  simp only [BitVec.getElem_rotateLeft]
  repeat' split
  all_goals first | (exfalso; omega) | exact getElem_congr rfl (by omega) _

theorem rotateLeft_xor (x y : Lane) (k : Nat) :
    (x ^^^ y).rotateLeft k = x.rotateLeft k ^^^ y.rotateLeft k := by
  ext i hi
  simp only [BitVec.getElem_rotateLeft, BitVec.getElem_xor]
  split <;> rfl

theorem rotateLeft_and (x y : Lane) (k : Nat) :
    (x &&& y).rotateLeft k = x.rotateLeft k &&& y.rotateLeft k := by
  ext i hi
  simp only [BitVec.getElem_rotateLeft, BitVec.getElem_and]
  split <;> rfl

theorem rotateLeft_zero' (k : Nat) : (0 : Lane).rotateLeft k = 0 := by
  ext i hi
  simp only [BitVec.getElem_rotateLeft]
  split <;> simp

theorem rotateLeft_ones (k : Nat) :
    (0xffffffffffffffff : Lane).rotateLeft k = 0xffffffffffffffff := by
  rw [show (0xffffffffffffffff : Lane) = BitVec.allOnes 64 from rfl]
  ext i hi
  simp only [BitVec.getElem_rotateLeft, BitVec.getElem_allOnes]
  split <;> rfl

/-! ## XORs of rotated lanes -/

/-- Lane `n / 64` of `A`, rotated left by `n % 64`. -/
def term (A : KState) (n : Nat) : Lane := (A[n / 64]!).rotateLeft (n % 64)

theorem xz (x : Lane) : x ^^^ 0 = x := BitVec.xor_zero

/-- The XOR of the terms of `l`. -/
def linD (A : KState) : List Nat → Lane
  | [] => 0
  | n :: l => term A n ^^^ linD A l

/-- `l` with `n` added, or removed if it is there; in order if `l` is. -/
def xins (n : Nat) : List Nat → List Nat
  | [] => [n]
  | m :: l => if n < m then n :: m :: l else if n = m then l else m :: xins n l

theorem linD_xins (A : KState) (n : Nat) (l : List Nat) : linD A (xins n l) = term A n ^^^ linD A l := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    simp only [xins]
    split
    · rfl
    · split
      · rename_i h; subst h
        simp only [linD, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
      · simp only [linD, ih]
        rw [← BitVec.xor_assoc, BitVec.xor_comm (term A m), BitVec.xor_assoc]

/-- The XOR of two XORs. -/
def xorL (a b : List Nat) : List Nat := a.foldr xins b

theorem linD_xorL (A : KState) (a b : List Nat) : linD A (xorL a b) = linD A a ^^^ linD A b := by
  induction a with
  | nil => simp [xorL, linD]
  | cons n a ih =>
    simp only [xorL, List.foldr_cons] at *
    rw [linD_xins, ih, linD, BitVec.xor_assoc]

/-- Term `n` rotated left by `k`. -/
def rotCode (k n : Nat) : Nat := n / 64 * 64 + (n % 64 + k) % 64

theorem term_rotCode (A : KState) (k n : Nat) : term A (rotCode k n) = (term A n).rotateLeft k := by
  have h1 : rotCode k n / 64 = n / 64 := by simp only [rotCode]; omega_using []
  have h2 : rotCode k n % 64 = (n % 64 + k) % 64 := by simp only [rotCode]; omega_using []
  rw [term, term, h1, h2, rotateLeft_rotateLeft]

/-- An XOR rotated left by `k`. -/
def rotL (k : Nat) (l : List Nat) : List Nat := l.foldr (fun n acc => xins (rotCode k n) acc) []

theorem linD_rotL (A : KState) (k : Nat) (l : List Nat) : linD A (rotL k l) = (linD A l).rotateLeft k := by
  induction l with
  | nil => exact (rotateLeft_zero' k).symm
  | cons n l ih =>
    simp only [rotL, List.foldr_cons] at *
    rw [linD_xins, ih, term_rotCode, linD, rotateLeft_xor]

/-! ## Terms -/

/-- An XOR of rotated input lanes (`lin`), of `¬b ∧ c` for such XORs `b` and
`c` (`ands`), and of the round constant if `rc`. -/
structure Val where
  lin : List Nat
  ands : List (List Nat × List Nat)
  rc : Bool
  deriving DecidableEq

/-- The XOR of the `¬b ∧ c` of `l`. -/
def andsD (A : KState) : List (List Nat × List Nat) → Lane
  | [] => 0
  | p :: l => ((linD A p.1 ^^^ 0xffffffffffffffff) &&& linD A p.2) ^^^ andsD A l

theorem andsD_append (A : KState) (a b : List (List Nat × List Nat)) :
    andsD A (a ++ b) = andsD A a ^^^ andsD A b := by
  induction a with
  | nil => simp [andsD]
  | cons p a ih => simp only [List.cons_append, andsD, ih, BitVec.xor_assoc]

/-- What a term denotes, of the lanes `A` and the round constant `rcw`. -/
def Val.den (A : KState) (rcw : Lane) (v : Val) : Lane :=
  linD A v.lin ^^^ andsD A v.ands ^^^ (bif v.rc then rcw else 0)

/-- The XOR of two terms. -/
def Val.xor (v w : Val) : Val := ⟨xorL v.lin w.lin, v.ands ++ w.ands, v.rc != w.rc⟩

theorem cond_bne (a b : Bool) (r : Lane) :
    (bif a != b then r else 0) = (bif a then r else 0) ^^^ (bif b then r else 0) := by
  cases a <;> cases b <;> simp

theorem Val.den_xor (A : KState) (rcw : Lane) (v w : Val) :
    (v.xor w).den A rcw = v.den A rcw ^^^ w.den A rcw := by
  simp only [Val.den, Val.xor, linD_xorL, andsD_append, cond_bne]
  ac_rfl

/-- A term with no round constant, rotated left by `k`. -/
def Val.rot (k : Nat) (v : Val) : Val :=
  ⟨rotL k v.lin, v.ands.map (fun p => (rotL k p.1, rotL k p.2)), false⟩

theorem andsD_rot (A : KState) (k : Nat) (l : List (List Nat × List Nat)) :
    andsD A (l.map (fun p => (rotL k p.1, rotL k p.2))) = (andsD A l).rotateLeft k := by
  induction l with
  | nil => exact (rotateLeft_zero' k).symm
  | cons p l ih =>
    simp only [List.map_cons, andsD, ih, linD_rotL, rotateLeft_xor, rotateLeft_and, rotateLeft_ones]

theorem Val.den_rot (A : KState) (rcw : Lane) (k : Nat) {v : Val} (h : v.rc = false) :
    (v.rot k).den A rcw = (v.den A rcw).rotateLeft k := by
  simp only [Val.den, Val.rot, h, linD_rotL, andsD_rot, rotateLeft_xor, Bool.cond_false, rotateLeft_zero']

/-- `x ⊕ (¬y ∧ z)`, for `y` and `z` XORs of rotated lanes. -/
def Val.chi (x y z : Val) : Option Val :=
  if y.ands = [] ∧ y.rc = false ∧ z.ands = [] ∧ z.rc = false then
    some ⟨x.lin, x.ands ++ [(y.lin, z.lin)], x.rc⟩
  else none

theorem Val.den_chi (A : KState) (rcw : Lane) {x y z v : Val} (h : Val.chi x y z = some v) :
    v.den A rcw = x.den A rcw ^^^ ((y.den A rcw ^^^ 0xffffffffffffffff) &&& z.den A rcw) := by
  simp only [Val.chi] at h
  split at h
  · rename_i hc
    obtain ⟨hy, hyr, hz, hzr⟩ := hc
    cases h
    simp only [Val.den, andsD_append, andsD, hy, hyr, hz, hzr, Bool.cond_false, xz]
    ac_rfl
  · cases h

/-! ## A round's output as terms -/

/-- The XOR of the five lanes of column `x`. -/
def colL (x : Nat) : List Nat := xorL [64 * x, 64 * (x + 5), 64 * (x + 10), 64 * (x + 15), 64 * (x + 20)] []

/-- `D[x]`. -/
def dL (x : Nat) : List Nat := xorL (rotL 1 (colL ((x + 1) % 5))) (colL ((x + 4) % 5))

/-- `B[x, y]`. -/
def bL (x y : Nat) : List Nat := rotL (rhoOff (piSrc x y)) (xorL [64 * piSrc x y] (dL ((x + 3 * y) % 5)))

/-- Lane `(x, y)` of the round's output. -/
def spec (x y : Nat) : Val :=
  ⟨bL x y, [(bL ((x + 1) % 5) y, bL ((x + 2) % 5) y)], x = 0 ∧ y = 0⟩

theorem term_lane (A : KState) (i : Nat) : term A (64 * i) = A[i]! := by
  simp only [term, show 64 * i / 64 = i by omega_using [], show 64 * i % 64 = 0 by omega_using []]
  exact Proof.Sha3.rotateLeft_zero _

theorem linD_colL (A : KState) (x : Nat) : linD A (colL x) = Proof.Sha3.C A x := by
  simp only [colL, linD_xorL, linD, term_lane, Proof.Sha3.C, xz]
  ac_rfl

theorem rotateRight_63 (v : Lane) : v.rotateRight 63 = v.rotateLeft 1 :=
  (Proof.Sha3.rotateLeft_eq v (k := 1) (by decide) (by decide)).symm

theorem linD_dL (A : KState) (x : Nat) : linD A (dL x) = Proof.Sha3.D A x := by
  simp only [dL, linD_xorL, linD_rotL, linD_colL, Proof.Sha3.D, rotateRight_63]

theorem linD_bL (A : KState) {x y : Nat} (hx : x < 5) (hy : y < 5) :
    linD A (bL x y) = Proof.Sha3.B A x y := by
  have hp : piSrc x y < 25 := by simp only [piSrc]; omega_using [hx, hy]
  simp only [bL, linD_rotL, linD_xorL, linD, term_lane, linD_dL, xz, Proof.Sha3.B,
    Proof.Sha3.rotl_eq _ (Proof.Sha3.rhoOff_lt _ hp)]

theorem spec_den (A : KState) (rcw : Lane) {x y : Nat} (hx : x < 5) (hy : y < 5) :
    (spec x y).den A rcw = Proof.Sha3.out A rcw x y := by
  simp only [Val.den, spec, andsD, linD_bL A hx hy, linD_bL A (Nat.mod_lt _ (by decide)) hy,
    Proof.Sha3.out, xz]
  by_cases h : x = 0 ∧ y = 0
  · rw [ite_eq_left h, decide_eq_true h, Bool.cond_true]; ac_rfl
  · rw [ite_eq_right h, decide_eq_false h, Bool.cond_false, xz]; ac_rfl

end VG.Proof.Sha3.Zmm

/-!
## Keccak-f[1600] on x86-64 with AVX-512: the rounds, run on terms

What each quadword of `zmm0`–`zmm15` holds while the rounds of
`Impl/Sha3/X86_64/Zmm.lean` run, as a term (`AL`): a lane as a term in the
lanes of the round's input (`Val`, above), a constant,
or a value nothing is known of. `absStep` runs an instruction of the rounds
(`Op`) on the terms of the sixteen registers (`AS`), and `absStep_ok` says
that it is sound: if the terms hold of a state (`Models`), the instruction
runs, and the terms it gives hold of the state after it, which differs from
the first only in the vector registers (`Keep`). `absRun_ok` says so of a
list of them, as a weakest precondition.
-/


namespace VG.Proof.Sha3.X86_64.Zmm

open VG VG.X86_64 VG.Impl.Sha3.X86_64.Zmm
open VG.Proof.Sha3.Zmm (KState Val)
open VG.Spec.Sha3 (Lane)

/-! ## `vpternlogq` -/

theorem ternlog_96' (a b c : BitVec 128) : ternlog a b c 0x96 = a ^^^ b ^^^ c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ternlog, List.range, List.range.loop, List.foldl, BitVec.reduceGetLsb, Bool.false_eq_true, ↓reduceIte]
  simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.reducePow, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff,
    decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor,
    hi, decide_true, Bool.true_and, BitVec.ofNat_eq_ofNat, BitVec.getLsbD_zero, Bool.false_or]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

theorem ternlog_d2 (a b c : BitVec 128) : ternlog a b c 0xd2 = a ^^^ (~~~b &&& c) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ternlog, List.range, List.range.loop, List.foldl, BitVec.reduceGetLsb, Bool.false_eq_true, ↓reduceIte]
  simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.reducePow, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff,
    decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor,
    hi, decide_true, Bool.true_and, BitVec.ofNat_eq_ofNat, BitVec.getLsbD_zero, Bool.false_or]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

theorem ternlog_9a (a b c : BitVec 128) : ternlog a b c 0x9a = c ^^^ (~~~b &&& a) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ternlog, List.range, List.range.loop, List.foldl, BitVec.reduceGetLsb, Bool.false_eq_true, ↓reduceIte]
  simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.reducePow, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff,
    decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor,
    hi, decide_true, Bool.true_and, BitVec.ofNat_eq_ofNat, BitVec.getLsbD_zero, Bool.false_or]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

theorem ternlog_c6 (a b c : BitVec 128) : ternlog a b c 0xc6 = b ^^^ (~~~a &&& c) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ternlog, List.range, List.range.loop, List.foldl, BitVec.reduceGetLsb, Bool.false_eq_true, ↓reduceIte]
  simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.reducePow, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff,
    decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor,
    hi, decide_true, Bool.true_and, BitVec.ofNat_eq_ofNat, BitVec.getLsbD_zero, Bool.false_or]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

/-! ## Quadwords -/

theorem qword_xor' (x y : BitVec 128) (i : Nat) : qword (x ^^^ y) i = qword x i ^^^ qword y i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [qword, hj]

theorem qword_chi (x y z : BitVec 128) {i : Nat} (hi : i < 2) :
    qword (x ^^^ (~~~y &&& z)) i = qword x i ^^^ ((qword y i ^^^ 0xffffffffffffffff) &&& qword z i) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have e : (0xffffffffffffffff : BitVec 64).getLsbD j = true := by
    rw [show (0xffffffffffffffff : BitVec 64) = BitVec.allOnes 64 from rfl, BitVec.getLsbD_allOnes]; simp [hj]
  simp only [qword, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, BitVec.getLsbD_xor,
    BitVec.getLsbD_and, BitVec.getLsbD_not, e, show 64 * i + j < 128 by omega_using [hi, hj]]
  cases y.getLsbD (64 * i + j) <;> rfl

theorem qword_app0' (a b : BitVec 64) : qword (a ++ b) 0 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [qword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

theorem qword_app1' (a b : BitVec 64) : qword (a ++ b) 1 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [qword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

/-- Quadword `j % 2` of the lane `j / 2` made of quadwords `g`. -/
theorem qword_pair (g : Nat → BitVec 64) (j : Nat) :
    qword (g (2 * (j / 2) + 1) ++ g (2 * (j / 2))) (j % 2) = g j := by
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · rw [h, qword_app0']; congr 1; omega_using [h]
  · rw [h, qword_app1']; congr 1; omega_using [h]

theorem qword_ror' (x : BitVec 128) (n : BitVec 8) {i : Nat} (hi : i < 2) :
    qword (rorQwords x n) i = (qword x i).rotateRight (n.toNat % 64) := by
  rcases (by omega_using [hi] : i = 0 ∨ i = 1) with rfl | rfl <;> simp [rorQwords, qword_app0', qword_app1']

theorem mod2_lt {j : Nat} : j % 2 < 2 := Nat.mod_lt _ (by decide)

theorem div2_lt {j : Nat} (hj : j < 8) : j / 2 < 4 := by omega_using [hj]

/-- Quadword `j` of `zmm r` after a write of lanes `f` to `zmm d`. -/
theorem zqword_setZ (s : State) (d r : XReg) (f : Nat → BitVec 128) {j : Nat} (hj : j < 8) :
    (s.setZ d (f 0) (f 1) (f 2) (f 3)).zqword r j = if r = d then qword (f (j / 2)) (j % 2) else s.zqword r j := by
  simp only [State.zqword, State.zlane_setZ _ _ _ _ _ _ _ (div2_lt hj), pick4_lanes f (div2_lt hj)]
  split <;> rfl

/-- Quadword `j` of `zmm r` after a 256-bit write of `lo` and `hi` to `ymm d`. -/
theorem zqword_setV (s : State) (d r : XReg) (lo hi : BitVec 128) {j : Nat} (hj : j < 8) :
    (s.setV .l256 d lo hi).zqword r j =
      if r = d then (if j / 2 = 0 then qword lo (j % 2) else if j / 2 = 1 then qword hi (j % 2) else 0)
      else s.zqword r j := by
  simp only [State.zqword, State.zlane, State.lane, State.setV]
  by_cases h : r = d
  · subst h
    rcases (by omega_using [hj] : j / 2 = 0 ∨ j / 2 = 1 ∨ j / 2 = 2 ∨ j / 2 = 3) with e | e | e | e <;>
      simp [e, qword]
  · simp [h]

/-! ## The registers -/

theorem zr_inj : ∀ a < 16, ∀ b < 16, zr a = zr b → a = b := by decide

/-- What a quadword holds: a term, a constant, or nothing known. -/
inductive AL
  | val (v : Val)
  | cst (c : Nat)
  | junk
  deriving DecidableEq

/-- `x` is what `a` says, for the lanes `A` of the round's input and its round constant `rcw`. -/
def AL.Den (A : KState) (rcw : Lane) : AL → BitVec 64 → Prop
  | .val v, x => x = v.den A rcw
  | .cst c, x => x = BitVec.ofNat 64 c
  | .junk, _ => True

/-- The XOR of two quadwords. -/
def AL.xor : AL → AL → AL
  | .val v, .val w => .val (v.xor w)
  | .val v, .cst c => if c = 0 then .val v else .junk
  | .cst c, .val w => if c = 0 then .val w else .junk
  | _, _ => .junk

/-- A quadword rotated left by `k`. -/
def AL.rot (k : Nat) : AL → AL
  | .val v => if v.rc then .junk else .val (v.rot k)
  | _ => .junk

/-- `x ⊕ (¬y ∧ z)`. -/
def AL.chi : AL → AL → AL → AL
  | .val x, .val y, .val z => match Val.chi x y z with | some v => .val v | none => .junk
  | _, _, _ => .junk

/-- `vpternlogq` of quadwords of `d`, `a` and `b` (the destination and the
two sources), with the immediates the rounds use. -/
def AL.tern (imm : BitVec 8) (d a b : AL) : AL :=
  if imm = 0x96 then (d.xor a).xor b
  else if imm = 0xd2 then AL.chi d a b
  else if imm = 0x9a then AL.chi b a d
  else if imm = 0xc6 then AL.chi a d b
  else .junk

section
variable {A : KState} {rcw : Lane}

theorem AL.den_xor {a b : AL} {x y : BitVec 64} (ha : a.Den A rcw x) (hb : b.Den A rcw y) :
    (a.xor b).Den A rcw (x ^^^ y) := by
  cases a <;> cases b <;> simp only [AL.xor] <;> try trivial
  · simp only [AL.Den] at *; rw [ha, hb, Val.den_xor]
  · split
    · next h => simp only [AL.Den] at *; rw [ha, hb, h]; exact BitVec.xor_zero
    · trivial
  · split
    · next h => simp only [AL.Den] at *; rw [ha, hb, h]; exact BitVec.zero_xor
    · trivial

theorem AL.den_rot {a : AL} {x : BitVec 64} (k : Nat) (ha : a.Den A rcw x) :
    (a.rot k).Den A rcw (x.rotateLeft k) := by
  cases a <;> simp only [AL.rot] <;> try trivial
  rename_i v
  cases h : v.rc
  · simp only [Bool.false_eq_true, ite_false, AL.Den] at *; rw [ha, Val.den_rot A rcw k h]
  · trivial

theorem AL.den_chi {a b c : AL} {x y z : BitVec 64} (ha : a.Den A rcw x) (hb : b.Den A rcw y)
    (hc : c.Den A rcw z) : (AL.chi a b c).Den A rcw (x ^^^ ((y ^^^ 0xffffffffffffffff) &&& z)) := by
  cases a <;> cases b <;> cases c <;> simp only [AL.chi] <;> try trivial
  split
  · rename_i h; simp only [AL.Den] at *; rw [ha, hb, hc, Val.den_chi A rcw h]
  · trivial

theorem AL.den_tern {d a b : AL} {x y z : BitVec 128} {i : Nat} (hi : i < 2) (imm : BitVec 8)
    (hd : d.Den A rcw (qword x i)) (ha : a.Den A rcw (qword y i)) (hb : b.Den A rcw (qword z i)) :
    (AL.tern imm d a b).Den A rcw (qword (ternlog x y z imm) i) := by
  simp only [AL.tern]
  split
  · subst_vars; rw [ternlog_96', qword_xor', qword_xor']; exact AL.den_xor (AL.den_xor hd ha) hb
  split
  · subst_vars; rw [ternlog_d2, qword_chi _ _ _ hi]; exact AL.den_chi hd ha hb
  split
  · subst_vars; rw [ternlog_9a, qword_chi _ _ _ hi]; exact AL.den_chi hb ha hd
  split
  · subst_vars; rw [ternlog_c6, qword_chi _ _ _ hi]; exact AL.den_chi ha hd hb
  trivial

end

/-! ## The sixteen registers -/

/-- The terms of the eight quadwords of each of `zmm0`–`zmm15`. -/
abbrev AS := List (List AL)

/-- Quadword `j` of register `r`. -/
def AS.get (a : AS) (r j : Nat) : AL := (a.getD r []).getD j .junk

/-- Eight quadwords. -/
def lanes (f : Nat → AL) : List AL := [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7]

theorem lanes_get (f : Nat → AL) {j : Nat} (hj : j < 8) : (lanes f).getD j .junk = f j := by
  rcases (by omega_using [hj] : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem AS.get_set (a : AS) {d : Nat} (hd : d < a.length) (l : List AL) (r j : Nat) :
    AS.get (a.set d l) r j = if r = d then l.getD j .junk else a.get r j := by
  simp only [AS.get, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : r = d
  · subst h; simp [hd]
  · simp [Ne.symm h, h]

/-- The terms of `a` hold of `s`: `a` has the sixteen registers, and each
quadword of each holds what `a` says. -/
def Models (A : KState) (rcw : Lane) (a : AS) (s : State) : Prop :=
  a.length = 16 ∧ ∀ r < 16, ∀ j < 8, (a.get r j).Den A rcw (s.zqword (zr r) j)

/-- What the rounds keep. -/
structure Keep (s s' : State) : Prop where
  gpr : s'.gpr = s.gpr
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  syms : s'.syms = s.syms

theorem Keep.refl (s : State) : Keep s s := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Keep.trans {s₁ s₂ s₃ : State} (h₁ : Keep s₁ s₂) (h₂ : Keep s₂ s₃) : Keep s₁ s₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2, h₂.3.trans h₁.3, h₂.4.trans h₁.4, h₂.5.trans h₁.5⟩

theorem Keep.setZ (s : State) (d : XReg) (a b c e : BitVec 128) : Keep s (s.setZ d a b c e) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Keep.setV (s : State) (d : XReg) (lo hi : BitVec 128) : Keep s (s.setV .l256 d lo hi) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

section
variable {A : KState} {rcw : Lane}

/-- A write of lanes `f` to register `d`, whose quadwords `L` says. -/
theorem Models.setZ {a : AS} {s : State} (hm : Models A rcw a s) {d : Nat} (hd : d < 16)
    (f : Nat → BitVec 128) (L : Nat → AL) (hL : ∀ j < 8, (L j).Den A rcw (qword (f (j / 2)) (j % 2))) :
    Models A rcw (a.set d (lanes L)) (s.setZ (zr d) (f 0) (f 1) (f 2) (f 3)) := by
  refine ⟨by rw [List.length_set, hm.1], fun r hr j hj => ?_⟩
  rw [AS.get_set a (by rw [hm.1]; exact hd), zqword_setZ _ _ _ _ hj]
  by_cases h : r = d
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, lanes_get _ hj]; exact hL j hj
  · rw [ite_eq_right h, ite_eq_right (fun e => h (zr_inj r hr d hd e))]; exact hm.2 r hr j hj

/-- A 256-bit write of `lo` and `hi` to register `d`. -/
theorem Models.setV {a : AS} {s : State} (hm : Models A rcw a s) {d : Nat} (hd : d < 16)
    (lo hi : BitVec 128) (L : Nat → AL)
    (hL : ∀ j < 8, (L j).Den A rcw
      (if j / 2 = 0 then qword lo (j % 2) else if j / 2 = 1 then qword hi (j % 2) else 0)) :
    Models A rcw (a.set d (lanes L)) (s.setV .l256 (zr d) lo hi) := by
  refine ⟨by rw [List.length_set, hm.1], fun r hr j hj => ?_⟩
  rw [AS.get_set a (by rw [hm.1]; exact hd), zqword_setV _ _ _ _ _ hj]
  by_cases h : r = d
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, lanes_get _ hj]; exact hL j hj
  · rw [ite_eq_right h, ite_eq_right (fun e => h (zr_inj r hr d hd e))]; exact hm.2 r hr j hj

theorem Models.get {a : AS} {s : State} (hm : Models A rcw a s) {r j : Nat} (hr : r < 16) (hj : j < 8) :
    (a.get r j).Den A rcw (s.zqword (zr r) j) := hm.2 r hr j hj

/-- Registers beyond the sixteen hold nothing known. -/
theorem Models.get' {a : AS} {s : State} (hm : Models A rcw a s) (r : Nat) {j : Nat} (hj : j < 8) :
    (a.get r j).Den A rcw (s.zqword (zr r) j) := by
  by_cases hr : r < 16
  · exact hm.get hr hj
  · have : a.get r j = .junk := by
      simp only [AS.get, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (show a.length ≤ r by omega_using [hr, hm.1])]
      rfl
    rw [this]; trivial

end

/-! ## The instructions -/

/-- What the vector quadword index `c` selects. -/
def AL.idx (c : AL) (f : Nat → AL) : AL :=
  match c with
  | .cst c => f (c % 8)
  | _ => .junk

/-- What a rotation by the counts in `c` gives. -/
def AL.rotBy (c : AL) (x : AL) : AL :=
  match c with
  | .cst c => x.rot (c % 64)
  | _ => .junk

/-- The round constant of the round, and zeros. -/
def rcLanes : List AL := lanes fun j => if j = 0 then .val ⟨[], [], true⟩ else .cst 0

/-- An instruction of round `k` of a block, on the terms `a`: `none` if it
writes a register beyond the sixteen, loads a constant beyond the table, or
loads the round constant of another round. -/
def absStep (k : Nat) (op : Op) (a : AS) : Option AS :=
  match op with
  | .perm d i s => if d < 16 then some (a.set d (lanes fun j => (a.get i j).idx (a.get s))) else none
  | .rolv d s c => if d < 16 then some (a.set d (lanes fun j => (a.get c j).rotBy (a.get s j))) else none
  | .rol1 d s => if d < 16 then some (a.set d (lanes fun j => (a.get s j).rot 1)) else none
  | .xor d x y => if d < 16 then some (a.set d (lanes fun j => (a.get x j).xor (a.get y j))) else none
  | .tern d x y imm =>
    if d < 16 then some (a.set d (lanes fun j => AL.tern imm (a.get d j) (a.get x j) (a.get y j))) else none
  | .mov d s => if d < 16 then some (a.set d (lanes fun j => a.get s j)) else none
  | .ldc d c =>
    if d < 16 ∧ cAt c < 2 ^ 32 ∧ cAt c + 8 ≤ tbl.length then
      some (a.set d (lanes fun j => .cst (tbl.getD (cAt c + j) 0).toNat))
    else none
  | .ldrc d j => if d < 16 ∧ j = k then some (a.set d rcLanes) else none

/-- A list of them. -/
def absRun (k : Nat) : List Op → AS → Option AS
  | [], a => some a
  | op :: ops, a => (absStep k op a).bind (absRun k ops)

/-- Where round `k` of the block finds its round constant: `rcw` and three
zeros, at word `o` of the table, `rcx + 768 + 32 k` bytes from its start. -/
def RcAt (s : State) (k : Nat) (rcw : Lane) : Prop :=
  ∃ o, (s.gpr .rcx + BitVec.ofInt 64 ((768 + 32 * k : Nat) : Int)).toNat = 8 * o ∧ o + 4 ≤ tbl.length ∧
    tbl.getD o 0 = rcw ∧ tbl.getD (o + 1) 0 = 0 ∧ tbl.getD (o + 2) 0 = 0 ∧ tbl.getD (o + 3) 0 = 0

theorem exec_ztbl {s : State} {d : XReg} {m : MemOp} {name : String} {ws : List (BitVec 64)} {o : Nat}
    (hb : s.gpr m.base = s.syms name) (ho : (s.ea m - s.syms name).toNat = 8 * o) (hl : o + 8 ≤ ws.length) :
    exec (.vmovdqu32Tbl d m name ws) s = some (s.setZ d (ws.getD (o + 1) 0 ++ ws.getD (o + 0) 0)
      (ws.getD (o + 3) 0 ++ ws.getD (o + 2) 0) (ws.getD (o + 5) 0 ++ ws.getD (o + 4) 0)
      (ws.getD (o + 7) 0 ++ ws.getD (o + 6) 0)) := by
  simp only [exec, hb, ho, show 8 * o % 8 = 0 by omega_using [], show 8 * o / 8 = o by omega_using [], hl,
    and_self, ite_true]

theorem exec_ytbl {s : State} {d : XReg} {m : MemOp} {name : String} {ws : List (BitVec 64)} {o : Nat}
    (hb : s.gpr m.base = s.syms name) (ho : (s.ea m - s.syms name).toNat = 8 * o) (hl : o + 4 ≤ ws.length) :
    exec (.vmovdquTbl d m name ws) s = some (s.setV .l256 d (ws.getD (o + 1) 0 ++ ws.getD (o + 0) 0)
      (ws.getD (o + 3) 0 ++ ws.getD (o + 2) 0)) := by
  simp only [exec, hb, ho, show 8 * o % 8 = 0 by omega_using [], show 8 * o / 8 = o by omega_using [], hl,
    and_self, ite_true]

theorem ea_ldc (s : State) (c : Nat) (h8 : s.gpr .r8 = s.syms tblName) (hc : 8 * cAt c < 2 ^ 63) :
    (s.ea { base := .r8, disp := ((8 * cAt c : Nat) : Int) } - s.syms tblName).toNat = 8 * cAt c := by
  simp only [State.ea, h8]
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofInt]
  omega_using [hc]

theorem ea_ldrc (s : State) (j : Nat) (h8 : s.gpr .r8 = s.syms tblName) :
    (s.ea { base := .r8, index := some .rcx, disp := ((768 + 32 * j : Nat) : Int) } - s.syms tblName) =
      s.gpr .rcx + BitVec.ofInt 64 ((768 + 32 * j : Nat) : Int) := by
  simp only [State.ea, h8, BitVec.mul_one]
  rw [BitVec.add_assoc, BitVec.add_comm, BitVec.add_sub_cancel]

section
variable {A : KState} {rcw : Lane} {a : AS}

theorem ofNat_toNat_mod (x : BitVec 64) (c n : Nat) (hn : n ∣ 2 ^ 64) (h : x = BitVec.ofNat 64 c) :
    x.toNat % n = c % n := by
  subst h; rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ hn]

theorem AL.den_idx {c : AL} {f : Nat → AL} {s : State} {x : XReg} {y : BitVec 64}
    (hc : c.Den A rcw y) (hf : ∀ i < 8, (f i).Den A rcw (s.zqword x i)) :
    (c.idx f).Den A rcw (s.zqword x (y.toNat % 8)) := by
  cases c <;> simp only [AL.idx] <;> try trivial
  rename_i c
  rw [ofNat_toNat_mod y c 8 (by decide) hc]
  exact hf _ (Nat.mod_lt _ (by decide))

theorem AL.den_rotBy {c x : AL} {y z : BitVec 64} (hc : c.Den A rcw y) (hx : x.Den A rcw z) :
    (c.rotBy x).Den A rcw (z.rotateLeft (y.toNat % 64)) := by
  cases c <;> simp only [AL.rotBy] <;> try trivial
  rename_i c
  rw [ofNat_toNat_mod y c 64 (by decide) hc]
  exact AL.den_rot _ hx

theorem zx (x : Lane) : 0 ^^^ x = x := BitVec.zero_xor

theorem exec_zop (z : ZOp) (s : State) : exec (.zop z) s = some (z.exec s) := rfl

theorem rotateRight_63' (v : BitVec 64) : v.rotateRight 63 = v.rotateLeft 1 :=
  (Proof.Sha3.rotateLeft_eq v (k := 1) (by decide) (by decide)).symm

/-- The lanes of a result whose quadwords are `g`. -/
abbrev ofQ (g : Nat → BitVec 64) (i : Nat) : BitVec 128 := g (2 * i + 1) ++ g (2 * i)

theorem exec_perm (s : State) (d i x : Nat) :
    exec (Op.perm d i x).instr s = some (s.setZ (zr d) (ofQ (s.permQword (zr i) (zr x)) 0)
      (ofQ (s.permQword (zr i) (zr x)) 1) (ofQ (s.permQword (zr i) (zr x)) 2) (ofQ (s.permQword (zr i) (zr x)) 3)) := rfl

theorem exec_rolv (s : State) (d x c : Nat) :
    exec (Op.rolv d x c).instr s = some (s.setZ (zr d) (ofQ (s.rolvQword (zr x) (zr c)) 0)
      (ofQ (s.rolvQword (zr x) (zr c)) 1) (ofQ (s.rolvQword (zr x) (zr c)) 2) (ofQ (s.rolvQword (zr x) (zr c)) 3)) := rfl

/-- The lanes of `vprorq … 63`. -/
abbrev rorL (s : State) (x : Nat) (i : Nat) : BitVec 128 := rorQwords (s.zlane (zr x) i) 63

theorem exec_rol1 (s : State) (d x : Nat) :
    exec (Op.rol1 d x).instr s = some (s.setZ (zr d) (rorL s x 0) (rorL s x 1) (rorL s x 2) (rorL s x 3)) := rfl

/-- The lanes of `vpxorq`. -/
abbrev xorLn (s : State) (x y : Nat) (i : Nat) : BitVec 128 := s.zlane (zr x) i ^^^ s.zlane (zr y) i

theorem exec_xor (s : State) (d x y : Nat) :
    exec (Op.xor d x y).instr s = some (s.setZ (zr d) (xorLn s x y 0) (xorLn s x y 1) (xorLn s x y 2)
      (xorLn s x y 3)) := rfl

/-- The lanes of `vpternlogq`. -/
abbrev ternL (s : State) (d x y : Nat) (imm : BitVec 8) (i : Nat) : BitVec 128 :=
  ternlog (s.zlane (zr d) i) (s.zlane (zr x) i) (s.zlane (zr y) i) imm

theorem exec_tern (s : State) (d x y : Nat) (imm : BitVec 8) :
    exec (Op.tern d x y imm).instr s = some (s.setZ (zr d) (ternL s d x y imm 0) (ternL s d x y imm 1)
      (ternL s d x y imm 2) (ternL s d x y imm 3)) := rfl

theorem exec_mov (s : State) (d x : Nat) :
    exec (Op.mov d x).instr s = some (s.setZ (zr d) (s.zlane (zr x) 0) (s.zlane (zr x) 1) (s.zlane (zr x) 2)
      (s.zlane (zr x) 3)) := rfl

variable {s : State} (hm : Models A rcw a s)
include hm

theorem step_perm {d i x : Nat} (hd : d < 16) :
    ∃ s', exec (Op.perm d i x).instr s = some s' ∧
      Models A rcw (a.set d (lanes fun j => (a.get i j).idx (a.get x))) s' ∧ Keep s s' := by
  refine ⟨_, exec_perm s d i x, hm.setZ hd (ofQ (s.permQword (zr i) (zr x))) _ fun j hj => ?_,
    Keep.setZ _ _ _ _ _ _⟩
  rw [ofQ, qword_pair (s.permQword (zr i) (zr x))]
  exact AL.den_idx (hm.get' i hj) fun l hl => hm.get' x hl

theorem step_rolv {d x c : Nat} (hd : d < 16) :
    ∃ s', exec (Op.rolv d x c).instr s = some s' ∧
      Models A rcw (a.set d (lanes fun j => (a.get c j).rotBy (a.get x j))) s' ∧ Keep s s' := by
  refine ⟨_, exec_rolv s d x c, hm.setZ hd (ofQ (s.rolvQword (zr x) (zr c))) _ fun j hj => ?_,
    Keep.setZ _ _ _ _ _ _⟩
  rw [ofQ, qword_pair (s.rolvQword (zr x) (zr c))]
  exact AL.den_rotBy (hm.get' c hj) (hm.get' x hj)

theorem step_rol1 {d x : Nat} (hd : d < 16) :
    ∃ s', exec (Op.rol1 d x).instr s = some s' ∧
      Models A rcw (a.set d (lanes fun j => (a.get x j).rot 1)) s' ∧ Keep s s' := by
  refine ⟨_, exec_rol1 s d x, hm.setZ hd (rorL s x) _ fun j hj => ?_, Keep.setZ _ _ _ _ _ _⟩
  rw [rorL, qword_ror' _ _ mod2_lt, show (63 : BitVec 8).toNat % 64 = 63 from rfl, rotateRight_63']
  exact AL.den_rot 1 (hm.get' x hj)

theorem step_xor {d x y : Nat} (hd : d < 16) :
    ∃ s', exec (Op.xor d x y).instr s = some s' ∧
      Models A rcw (a.set d (lanes fun j => (a.get x j).xor (a.get y j))) s' ∧ Keep s s' := by
  refine ⟨_, exec_xor s d x y, hm.setZ hd (xorLn s x y) _ fun j hj => ?_, Keep.setZ _ _ _ _ _ _⟩
  rw [xorLn, qword_xor']
  exact AL.den_xor (hm.get' x hj) (hm.get' y hj)

theorem step_tern {d x y : Nat} (imm : BitVec 8) (hd : d < 16) :
    ∃ s', exec (Op.tern d x y imm).instr s = some s' ∧
      Models A rcw (a.set d (lanes fun j => AL.tern imm (a.get d j) (a.get x j) (a.get y j))) s' ∧ Keep s s' :=
  ⟨_, exec_tern s d x y imm, hm.setZ hd (ternL s d x y imm) _ fun _ hj =>
    AL.den_tern mod2_lt imm (hm.get' d hj) (hm.get' x hj) (hm.get' y hj), Keep.setZ _ _ _ _ _ _⟩

theorem step_mov {d x : Nat} (hd : d < 16) :
    ∃ s', exec (Op.mov d x).instr s = some s' ∧
      Models A rcw (a.set d (lanes fun j => a.get x j)) s' ∧ Keep s s' :=
  ⟨_, exec_mov s d x, hm.setZ hd (s.zlane (zr x)) _ fun _ hj => hm.get' x hj, Keep.setZ _ _ _ _ _ _⟩

theorem step_ldc {d c : Nat} (hd : d < 16) (hc' : cAt c < 2 ^ 32) (hc : cAt c + 8 ≤ tbl.length)
    (h8 : s.gpr .r8 = s.syms tblName) :
    ∃ s', exec (Op.ldc d c).instr s = some s' ∧
      Models A rcw (a.set d (lanes fun j => .cst (tbl.getD (cAt c + j) 0).toNat)) s' ∧ Keep s s' := by
  have ho := ea_ldc s c h8 (by omega_using [hc'])
  refine ⟨_, exec_ztbl h8 ho hc, ?_, Keep.setZ _ _ _ _ _ _⟩
  refine hm.setZ hd (fun i => tbl.getD (cAt c + (2 * i + 1)) 0 ++ tbl.getD (cAt c + 2 * i) 0) _
    fun j hj => ?_
  rw [qword_pair (fun j => tbl.getD (cAt c + j) 0)]
  simp only [AL.Den, BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit hm in
theorem rc_lane {o : Nat} (h0 : tbl.getD o 0 = rcw) (h1 : tbl.getD (o + 1) 0 = 0) (h2 : tbl.getD (o + 2) 0 = 0)
    (h3 : tbl.getD (o + 3) 0 = 0) {j : Nat} (hj : j < 8) :
    (rcLanes.getD j .junk).Den A rcw (if j / 2 = 0 then qword (tbl.getD (o + 1) 0 ++ tbl.getD (o + 0) 0) (j % 2)
      else if j / 2 = 1 then qword (tbl.getD (o + 3) 0 ++ tbl.getD (o + 2) 0) (j % 2) else 0) := by
  rw [rcLanes, lanes_get _ hj]
  rcases (by omega_using [hj] : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show qword (tbl.getD (o + 1) 0 ++ tbl.getD (o + 0) 0) 0 = (0 ^^^ 0 ^^^ rcw : Lane)
    rw [qword_app0', Nat.add_zero, h0, zx, zx]
  · show qword (tbl.getD (o + 1) 0 ++ tbl.getD (o + 0) 0) 1 = BitVec.ofNat 64 0; rw [qword_app1', h1]; rfl
  · show qword (tbl.getD (o + 3) 0 ++ tbl.getD (o + 2) 0) 0 = BitVec.ofNat 64 0; rw [qword_app0', h2]; rfl
  · show qword (tbl.getD (o + 3) 0 ++ tbl.getD (o + 2) 0) 1 = BitVec.ofNat 64 0; rw [qword_app1', h3]; rfl
  all_goals rfl

theorem step_ldrc {d k : Nat} (hd : d < 16) (h8 : s.gpr .r8 = s.syms tblName) (hrc : RcAt s k rcw) :
    ∃ s', exec (Op.ldrc d k).instr s = some s' ∧ Models A rcw (a.set d rcLanes) s' ∧ Keep s s' := by
  obtain ⟨o, ho, hl, h0, h1, h2, h3⟩ := hrc
  refine ⟨_, exec_ytbl h8 (by rw [ea_ldrc s _ h8, ho]) hl, ?_, Keep.setV _ _ _ _⟩
  rw [show rcLanes = lanes (fun j => rcLanes.getD j .junk) from rfl]
  exact hm.setV hd _ _ _ fun j hj => rc_lane h0 h1 h2 h3 hj

omit hm in
/-- `absStep` is sound. -/
theorem absStep_ok {k : Nat} {op : Op} {a' : AS} (h : absStep k op a = some a') (hm : Models A rcw a s)
    (h8 : s.gpr .r8 = s.syms tblName) (hrc : RcAt s k rcw) :
    ∃ s', exec op.instr s = some s' ∧ Models A rcw a' s' ∧ Keep s s' := by
  cases op with
  | perm d i x => simp only [absStep] at h; split at h <;> cases h; exact step_perm hm ‹_›
  | rolv d x c => simp only [absStep] at h; split at h <;> cases h; exact step_rolv hm ‹_›
  | rol1 d x => simp only [absStep] at h; split at h <;> cases h; exact step_rol1 hm ‹_›
  | xor d x y => simp only [absStep] at h; split at h <;> cases h; exact step_xor hm ‹_›
  | tern d x y imm => simp only [absStep] at h; split at h <;> cases h; exact step_tern hm imm ‹_›
  | mov d x => simp only [absStep] at h; split at h <;> cases h; exact step_mov hm ‹_›
  | ldc d c =>
    simp only [absStep] at h; split at h <;> cases h
    obtain ⟨hd, hc', hc⟩ := ‹_ ∧ _›
    exact step_ldc hm hd hc' hc h8
  | ldrc d _ =>
    simp only [absStep] at h; split at h <;> cases h
    obtain ⟨hd, rfl⟩ := ‹_ ∧ _›
    exact step_ldrc hm hd h8 hrc

omit hm in
theorem RcAt.keep {s s' : State} (hk : Keep s s') {k : Nat} {rcw : Lane} (h : RcAt s k rcw) : RcAt s' k rcw := by
  unfold RcAt; rw [hk.gpr]; exact h

omit hm in
/-- `absRun` is sound. -/
theorem absRun_ok {k : Nat} : ∀ {ops : List Op} {a a' : AS} {s : State}, absRun k ops a = some a' →
    Models A rcw a s → s.gpr .r8 = s.syms tblName → RcAt s k rcw →
    WP isa (.block (ops.map Op.instr)) s fun s' => Models A rcw a' s' ∧ Keep s s'
  | [], _, _, s, h, hm, _, _ => by cases h; exact WP.block_nil ⟨hm, Keep.refl s⟩
  | op :: ops, a, a', s, h, hm, h8, hrc => by
    simp only [absRun, Option.bind_eq_some_iff] at h
    obtain ⟨a₁, h₁, h₂⟩ := h
    obtain ⟨s₁, he, hm₁, hk₁⟩ := absStep_ok h₁ hm h8 hrc
    rw [List.map_cons, WP.block_cons_iff]
    exact ⟨s₁, he, WP.mono (absRun_ok h₂ hm₁ (by rw [hk₁.gpr, hk₁.syms]; exact h8) (hrc.keep hk₁))
      fun s' ⟨m, k'⟩ => ⟨m, hk₁.trans k'⟩⟩

end

end VG.Proof.Sha3.X86_64.Zmm

namespace VG.Proof.Sha3.X86_64.Zmm

open VG VG.X86_64 VG.Impl.Sha3.X86_64.Zmm
open VG.Proof.Sha3.Zmm (KState Val spec)
open VG.Spec.Sha3 (Lane)

/-- Where round `k` of a block finds lane `i` of its input: quadword `j` of
`zmm r` for `(layout k)[i] = (r, j)`. The first round's is the rows, row `y`
in `zmm (pin y)`, as the last round leaves them. -/
def layout (k : Nat) : List (Nat × Nat) :=
  match k with
  | 0 => [(2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (1, 0), (1, 1), (1, 2),
      (1, 3), (1, 4), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (0, 0), (0, 1), (0, 2), (0, 3), (0, 4)]
  | 1 => [(5, 0), (6, 0), (1, 0), (3, 0), (0, 0), (5, 3), (6, 3), (1, 3), (3, 3), (0, 3), (5, 1), (6, 1), (1, 1),
      (3, 1), (0, 1), (5, 4), (6, 4), (1, 4), (3, 4), (0, 4), (5, 2), (6, 2), (1, 2), (3, 2), (0, 2)]
  | 2 => [(2, 0), (4, 3), (1, 1), (3, 4), (0, 2), (3, 0), (0, 3), (2, 1), (4, 4), (1, 2), (4, 0), (1, 3), (3, 1),
      (0, 4), (2, 2), (0, 0), (2, 3), (4, 1), (1, 4), (3, 2), (1, 0), (3, 3), (0, 1), (2, 4), (4, 2)]
  | 3 => [(2, 0), (1, 1), (0, 2), (5, 3), (6, 4), (0, 0), (5, 1), (6, 2), (2, 3), (1, 4), (6, 0), (2, 1), (1, 2),
      (0, 3), (5, 4), (1, 0), (0, 1), (5, 2), (6, 3), (2, 4), (5, 0), (6, 1), (2, 2), (1, 3), (0, 4)]
  | 4 => [(2, 0), (1, 3), (3, 1), (5, 4), (0, 2), (1, 0), (3, 3), (5, 1), (0, 4), (2, 2), (3, 0), (5, 3), (0, 1),
      (2, 4), (1, 2), (5, 0), (0, 3), (2, 1), (1, 4), (3, 2), (0, 0), (2, 3), (1, 1), (3, 4), (5, 2)]
  | _ => [(2, 0), (1, 2), (0, 4), (5, 1), (6, 3), (6, 0), (2, 2), (1, 4), (0, 1), (5, 3), (5, 0), (6, 2), (2, 4),
      (1, 1), (0, 3), (0, 0), (5, 2), (6, 4), (2, 1), (1, 3), (1, 0), (0, 2), (5, 4), (6, 1), (2, 3)]

/-- The code of round `k` of a block. -/
def roundCode (k : Nat) : List Op :=
  match k with
  | 0 => round0 | 1 => round1 | 2 => round2 | 3 => round3 | 4 => round4 | _ => round5

/-- Quadword `j` of `zmm r` in a layout: the input lane there, as a term. -/
def atLane (L : List (Nat × Nat)) (r j : Nat) : Option Nat :=
  (List.range 25).find? fun i => decide (L.getD i (0, 0) = (r, j))

/-- The terms of the registers at the start of a round whose input is in `L`:
its lanes where `L` says, the constants kept in registers, and nothing known
elsewhere. -/
def initAS (L : List (Nat × Nat)) : AS :=
  (List.range 16).map fun r => lanes fun j =>
    match atLane L r j with
    | some i => .val ⟨[64 * i], [], false⟩
    | none =>
      match pinned.find? (·.1 = r) with
      | some (_, c) => .cst (tbl.getD (cAt c + j) 0).toNat
      | none => .junk

/-- The terms `a` at the end of a round whose output is to be in `L`: each
lane of the output where `L` says, and the constants kept in registers. -/
def outOk (L : List (Nat × Nat)) (a : AS) : Bool :=
  L.length = 25 &&
  (List.range 25).all (fun i =>
    let p := L.getD i (0, 0)
    decide (p.1 < 16) && decide (p.2 < 8) && decide (a.get p.1 p.2 = .val (spec (i % 5) (i / 5)))) &&
  pinned.all fun (r, c) =>
    decide (r < 16) && (List.range 8).all fun j => decide (a.get r j = .cst (tbl.getD (cAt c + j) 0).toNat)

/-- Round `k` of a block, from the terms of its input in `layout k`, leaves
its output in `layout (k + 1)`. -/
def roundOk (k : Nat) : Bool :=
  match absRun k (roundCode k) (initAS (layout k)) with
  | some a => outOk (layout ((k + 1) % 6)) a
  | none => false

theorem roundOk_0 : roundOk 0 = true := by lit_decide
theorem roundOk_1 : roundOk 1 = true := by lit_decide
theorem roundOk_2 : roundOk 2 = true := by lit_decide
theorem roundOk_3 : roundOk 3 = true := by lit_decide
theorem roundOk_4 : roundOk 4 = true := by lit_decide
theorem roundOk_5 : roundOk 5 = true := by lit_decide

/-- The lanes `A` are where `L` says, and the constants kept in registers
where they are kept. -/
structure Holds (L : List (Nat × Nat)) (A : KState) (s : State) : Prop where
  lanes : ∀ i < 25, s.zqword (zr (L.getD i (0, 0)).1) (L.getD i (0, 0)).2 = A[i]!
  pins : ∀ p ∈ pinned, ∀ j < 8, s.zqword (zr p.1) j = tbl.getD (cAt p.2 + j) 0

/-- What `initAS` gives quadword `j` of `zmm r`. -/
def initF (L : List (Nat × Nat)) (r j : Nat) : AL :=
  match atLane L r j with
  | some i => .val ⟨[64 * i], [], false⟩
  | none =>
    match pinned.find? (·.1 = r) with
    | some (_, c) => .cst (tbl.getD (cAt c + j) 0).toNat
    | none => .junk

theorem initAS_get (L : List (Nat × Nat)) {r j : Nat} (hr : r < 16) (hj : j < 8) :
    (initAS L).get r j = initF L r j := by
  show (((List.range 16).map fun r => lanes (initF L r)).getD r []).getD j .junk = _
  rw [List.getD_eq_getElem?_getD (l := (List.range 16).map _), List.getElem?_map, List.getElem?_range hr,
    Option.map_some, Option.getD_some]
  exact lanes_get _ hj

theorem ofNat_toNat' (w : BitVec 64) : BitVec.ofNat 64 w.toNat = w := by simp

theorem models_init {L : List (Nat × Nat)} {A : KState} {rcw : Lane} {s : State} (hH : Holds L A s) :
    Models A rcw (initAS L) s := by
  refine ⟨by simp [initAS], fun r hr j hj => ?_⟩
  rw [initAS_get L hr hj]
  unfold initF
  split
  · rename_i i hi
    have hp := List.find?_some hi
    have hm := List.mem_of_find?_eq_some hi
    simp only [decide_eq_true_eq] at hp
    simp only [List.mem_range] at hm
    have := hH.lanes i hm
    rw [hp] at this
    simp only [AL.Den, Val.den, Proof.Sha3.Zmm.linD, Proof.Sha3.Zmm.andsD, Proof.Sha3.Zmm.term_lane,
      Bool.cond_false, Proof.Sha3.Zmm.xz]
    exact this
  · split
    · rename_i c hc
      have hp := List.find?_some hc
      have hm := List.mem_of_find?_eq_some hc
      simp only [decide_eq_true_eq] at hp
      have := hH.pins _ hm j hj
      simp only at hp this
      rw [hp] at this
      simp only [AL.Den, ofNat_toNat']
      exact this
    · trivial

theorem holds_out {L : List (Nat × Nat)} {a : AS} {A : KState} {rcw : Lane} {s : State}
    (h : outOk L a = true) (hm : Models A rcw a s) : Holds L (Proof.Sha3.outState A rcw) s := by
  simp only [outOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  obtain ⟨⟨_, hl⟩, hp⟩ := h
  refine ⟨fun i hi => ?_, fun p hp' j hj => ?_⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hl i hi
    have := hm.get h1 h2
    rw [h3] at this
    simp only [AL.Den] at this
    rw [this, Proof.Sha3.Zmm.spec_den A rcw (Nat.mod_lt _ (by decide)) (by omega_using [hi]),
      Proof.Sha3.getElem!_eq _ hi]
    simp only [Proof.Sha3.outState, Vector.getElem_ofFn]
  · obtain ⟨h1, h2⟩ := hp p hp'
    have := hm.get h1 hj
    rw [h2 j hj] at this
    simp only [AL.Den, ofNat_toNat'] at this
    exact this

/-- Round `k` of a block, with round constant `rcw`. -/
theorem round_ok {k : Nat} (hok : roundOk k = true) {A : KState} {rcw : Lane} {s : State}
    (hH : Holds (layout k) A s) (h8 : s.gpr .r8 = s.syms tblName) (hrc : RcAt s k rcw) :
    WP isa (.block ((roundCode k).map Op.instr)) s fun s' =>
      Holds (layout ((k + 1) % 6)) (Proof.Sha3.outState A rcw) s' ∧ Keep s s' := by
  unfold roundOk at hok
  split at hok
  · rename_i a ha
    exact WP.mono (absRun_ok ha (models_init hH) h8 hrc) fun s' ⟨m, kp⟩ => ⟨holds_out hok m, kp⟩
  · cases hok

end VG.Proof.Sha3.X86_64.Zmm
