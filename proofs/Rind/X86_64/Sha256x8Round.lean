module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Sha256x8Sim
public import Rind.Sha2Rounds
@[expose] public section

/-!
# A round of `sha256x8::compress`, checked by evaluation

The terms of the working variables a round leaves and of the schedule word
it expands, in the order and grouping the block computes them, and the
proof that they are FIPS 180-4's (`sha256Round` and `schedule_succ`). The
kernel then runs each round's code on terms (`arun`) and compares. Each
round starts from fresh variables, so the terms stay one round deep.
-/

open VG VG.X86_64 Rind.X86_64.Sha256x8 rind.spec rind.sha256_rounds

namespace rind.x86_64.sha256x8

/-- Working variable `p` of lane `l` as the round starts. -/
def wv (p l : Nat) : T := .var (.reg p l)
/-- Lane `l` of the schedule word in slot `j` at RCX. -/
def wt (j l : Nat) : T := .var (.mem .rcx j l)
/-- Lane `l` of the constant in slot `j` at R9. -/
def kt (j l : Nat) : T := .var (.mem .r9 j l)

/-- Σ as the block computes it: three rotations, xored left to right. -/
def bigT (x : T) (a b c : Nat) : T := .xor (.xor (.rotr x a) (.rotr x b)) (.rotr x c)
/-- σ: two rotations and a shift. -/
def smallT (x : T) (a b c : Nat) : T := .xor (.xor (.rotr x a) (.rotr x b)) (.shr x c)
def chT (e f g : T) : T := .xor (.and e f) (.andn e g)
/-- `Maj` as `(a | b) & c | a & b`. -/
def majT (a b c : T) : T := .or (.and (.or a b) c) (.and a b)

/-- `T1` of round `r` of a pass, lane `l`. -/
def t1T (r l : Nat) : T :=
  .add (.add (.add (.add (wv 7 l) (wt r l)) (kt r l)) (chT (wv 4 l) (wv 5 l) (wv 6 l)))
    (bigT (wv 4 l) 6 11 25)

/-- The schedule word sixteen after the one round `r` of a pass reads. -/
def wT (r l : Nat) : T :=
  .add (smallT (wt (r + 14) l) 17 19 10) (.add (.add (smallT (wt (r + 1) l) 7 18 3) (wt r l)) (wt (r + 9) l))

/-- Working variable `p` after round `r` of a pass: the new `a` and `e`,
and the others shifted along. -/
def nextT (r p l : Nat) : T :=
  if p = 0 then .add (t1T r l) (.add (bigT (wv 0 l) 2 13 22) (majT (wv 0 l) (wv 1 l) (wv 2 l)))
  else if p = 4 then .add (wv 3 l) (t1T r l)
  else wv (p - 1) l

/-! ## The terms are FIPS 180-4's -/

/-- The values round `o + r` starts from: lane `l`'s working variables
`s l`, its schedule `W l` from word `o` on at RCX, and the constants from
`o` on at R9. -/
def roundE (s W : Nat → List (BitVec 32)) (o : Nat) : V → BitVec 32
  | .reg p l => (s l)[p]!
  | .mem b j l => if b = .rcx then (W l)[o + j]! else if b = .r9 then sha256.K[o + j]! else 0

theorem maj_or (a b c : BitVec 32) : ((a ||| b) &&& c) ||| (a &&& b) = maj a b c := by
  unfold maj; ext i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_or]
  cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl

theorem nextT_eval (s W : Nat → List (BitVec 32)) (o r l p : Nat) (hp : p < 8) :
    (nextT r p l).eval (roundE s W o) = (sha256Round (W l) (s l) (o + r))[p]! := by
  unfold nextT
  interval_cases p <;>
    simp only [t1T, bigT, majT, chT, wv, wt, kt, T.eval, roundE, ↓reduceIte, reduceCtorEq, maj_or,
      sha256Round, List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.reduceSub,
      OfNat.ofNat_ne_zero, Nat.succ_ne_zero, Nat.reduceEqDiff, sha256.bigSigma0, sha256.bigSigma1, ch] <;>
    ac_rfl

theorem wT_eval (s W : Nat → List (BitVec 32)) (o r l : Nat) :
    (wT r l).eval (roundE s W o) = sha256.smallSigma1 (W l)[o + r + 14]! + (W l)[o + r + 9]! +
      sha256.smallSigma0 (W l)[o + r + 1]! + (W l)[o + r]! := by
  simp only [wT, smallT, wt, T.eval, roundE, ↓reduceIte, sha256.smallSigma0, sha256.smallSigma1,
    Nat.add_assoc]
  ac_rfl

/-! ## The rounds' code, run on terms -/

/-- `f p` for the register of working variable `p` in round `r` of a pass. -/
def regsOf (r : Nat) (f : Nat → Y) (q : XReg) : Option Y :=
  (List.range 8).findSome? fun p => if reg r p = q then some (f p) else none

theorem regsOf_some {r : Nat} {f : Nat → Y} {q : XReg} {y : Y} (h : regsOf r f q = some y) :
    ∃ p < 8, q = reg r p ∧ y = f p := by
  obtain ⟨p, hp, e⟩ := List.exists_of_findSome?_eq_some h
  split at e
  · rename_i hq
    cases e
    exact ⟨p, List.mem_range.mp hp, hq.symm, rfl⟩
  · cases e

/-- What round `r` of a pass knows as it starts: the working variables. -/
def start (r : Nat) : Abs := ⟨regsOf r fun p => Y.of (wv p), fun _ => none⟩

/-- An expanding round's plan: the sixteen words before the one it writes,
which is sixteen after the one it reads, and the constants. -/
def planE (r : Nat) : Plan :=
  ⟨fun b j => (b == .rcx && j < 16 + r) || (b == .r9 && j < 8), .rcx, (· == 16 + r)⟩

/-- A consuming round's plan: the pass's words and constants. -/
def planC : Plan := ⟨fun b j => (b == .rcx && j < 8) || (b == .r9 && j < 8), .rcx, fun _ => false⟩

/-- Whether `a` holds the working variables after round `r`, and if
`sch`, the schedule word it expanded. -/
def done (r : Nat) (sch : Bool) (a : Abs) : Bool :=
  (List.range 8).all (fun p => a.regs (reg (r + 1) p) == some (Y.of (nextT r p))) &&
    (!sch || a.out (16 + r) == some (Y.of (wT r)))

set_option maxRecDepth 100000 in
theorem expand_ok : ∀ r < 8, (arun (planE r) (start r) (sched r ++ round r)).map (done r true) = some true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem consume_ok : ∀ r < 8, (arun planC (start r) (round r)).map (done r false) = some true := by
  decide +kernel

theorem done_regs {r : Nat} {sch : Bool} {a : Abs} (h : done r sch a = true) :
    ∀ p < 8, a.regs (reg (r + 1) p) = some (Y.of (nextT r p)) := by
  intro p hp
  simp only [done, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h.1 p hp

theorem done_out {r : Nat} {a : Abs} (h : done r true a = true) : a.out (16 + r) = some (Y.of (wT r)) := by
  simp only [done, Bool.and_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at h
  exact h.2

end rind.x86_64.sha256x8
