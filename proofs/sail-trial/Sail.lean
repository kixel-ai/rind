module
/-
What rind's 175 A64 forms need of the support library that Sail's Lean output calls.

From src/sail_lean_backend/Sail/Sail.lean of Sail 0.20.1, commit
7b949c410ce669e8f61513b63bb3f952a5a350c9 of https://github.com/rems-project/sail,
the last release that held this library. By that file's history its authors are Léo Stefanesco,
Jakob von Raumer, Léon Frenot, Alasdair Armstrong, Ben Selfridge, Tobias Grosser, Valentin
Robert and Ryan Lahfa, most of whom the notice below leaves out. Sail's licence covers it:

  Sail

  Copyright (c) 2013-2025
    Kathyrn Gray
    Shaked Flur
    Stephen Kell
    Gabriel Kerneis
    Robert Norton-Wright
    Christopher Pulte
    Peter Sewell
    Alasdair Armstrong
    Brian Campbell
    Thomas Bauereiss
    Anthony Fox
    Jon French
    Dominic Mulligan
    Stephen Kell
    Mark Wassell
    Alastair Reid (Arm Ltd)

  All rights reserved.

  Redistribution and use in source and binary forms, with or without
  modification, are permitted provided that the following conditions
  are met:
  1. Redistributions of source code must retain the above copyright
     notice, this list of conditions and the following disclaimer.
  2. Redistributions in binary form must reproduce the above copyright
     notice, this list of conditions and the following disclaimer in
     the documentation and/or other materials provided with the
     distribution.

  THIS SOFTWARE IS PROVIDED BY THE AUTHOR AND CONTRIBUTORS ``AS IS''
  AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED
  TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A
  PARTICULAR PURPOSE ARE DISCLAIMED.  IN NO EVENT SHALL THE AUTHOR OR
  CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
  SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
  LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF
  USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND
  ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY,
  OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT
  OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF
  SUCH DAMAGE.

A definition is as it was there, with its implicit arguments written out, unless a comment says
CHANGED (and why) or OURS. The comments are ours.
-/
public import Std.Data.ExtDHashMap
@[expose] public section

set_option autoImplicit false

/-! ## Conversions

CHANGED. The original turned any `Int` into a `Nat` and any bit vector into one of another width
wherever Lean needed it, silently: a negative number became 0, and extra bits were dropped.
SMULL, SMLAL, SMLSL and SSHR came out wrong that way. Here Lean refuses such text. The text of
Sail's output is marked, visibly, wherever a conversion is meant, and a conversion that would
lose something gives a value nothing can be proven about. -/

/-- Some natural number. Being `opaque`, it equals nothing we can name. -/
opaque Sail.negative (i : Int) : Nat := panic! s!"{i} is not a natural number"

/-- Some vector. Being `opaque`, it equals nothing we can name. -/
opaque Sail.otherWidth {v : Nat} (_ : BitVec v) (w : Nat) : BitVec w := panic! s!"width {v} is not {w}"

/-- The mark for an `Int` used as a `Nat`: the same number, if it is one. -/
def Int.nat! : Int → Nat
  | .ofNat n => n
  | .negSucc n => Sail.negative (.negSucc n)

/-- The mark for a width Lean cannot see is right: the same vector, if it is. -/
def BitVec.width! {v w : Nat} (x : BitVec v) : BitVec w :=
  if h : v = w then x.cast h else Sail.otherWidth x w

/-- The same two marks, for the result of a program. -/
def EStateM.nat! {ε σ : Type} (p : EStateM ε σ Int) : EStateM ε σ Nat := do return (← p).nat!
def EStateM.width! {ε σ : Type} {v w : Nat} (p : EStateM ε σ (BitVec v)) : EStateM ε σ (BitVec w) := do
  return (← p).width!

namespace Sail

/-! ## Bit vectors

Bit 0 is the lowest. The bounds quoted are those of Sail's `lib/vector.sail`, which Sail's own
type checker enforces. Outside them a definition still gives some value: a bit past the end
reads as 0, and `hi - lo` stops at 0. -/
namespace BitVec
variable {w : Nat}

abbrev length (_ : BitVec w) : Nat := w

def toNatInt (x : BitVec w) : Int := Int.ofNat x.toNat

def signExtend (x : BitVec w) (w' : Nat) : BitVec w' := x.signExtend w'

def zeroExtend (x : BitVec w) (w' : Nat) : BitVec w' := x.zeroExtend w'

/-- Bits `hi` down to `lo`, both included: `0 <= lo <= hi < w`. -/
def extractLsb (x : BitVec w) (hi lo : Nat) : BitVec (hi - lo + 1) := x.extractLsb hi lo

/-- The `len` bits from bit `start` up. -/
def slice (x : BitVec w) (start len : Nat) : BitVec len := x.extractLsb' start len

/-- `x` with the `len` bits from bit `start` up replaced by `y`. -/
def updateSubrange' (x : BitVec w) (start len : Nat) (y : BitVec len) : BitVec w :=
  let mask := ~~~(((BitVec.allOnes len).zeroExtend w) <<< start)
  let y' := ((y.zeroExtend w) <<< start)
  (mask &&& x) ||| y'

/-- `x` with bit `n` replaced by `b`: `0 <= n < w`. -/
def update (x : BitVec w) (n : Nat) (b : BitVec 1) := updateSubrange' x n _ b

/-- `x` with bits `hi` down to `lo` replaced by `y`: `0 <= lo <= hi < w`. -/
def updateSubrange (x : BitVec w) (hi lo : Nat) (y : BitVec (hi - lo + 1)) : BitVec w :=
  updateSubrange' x lo _ y

def replicateBits (x : BitVec w) (i : Nat) := BitVec.replicate i x

/-- Bit `i`: `0 <= i < w`. -/
def access (x : BitVec w) (i : Nat) : BitVec 1 := BitVec.ofBool x[i]!

def addInt (x : BitVec w) (i : Int) : BitVec w := x + BitVec.ofInt w i

/-- The listed bits, the first on top. -/
def join1 (xs : List (BitVec 1)) : BitVec xs.length :=
  (BitVec.ofBoolListBE (xs.map fun x => x[0])).cast (by simp)

end BitVec

/-- `v` with element `n` replaced by `a`: `0 <= n < m`. -/
def vectorUpdate {α : Type} {m : Nat} (v : Vector α m) (n : Nat) (a : α) : Vector α m := v.set! n a

/-- The `len` bits from bit `start` of `bv` up, replaced by `bv'`. -/
def set_slice {n : Nat} (m : Nat) (bv : BitVec n) (start : Nat) (bv' : BitVec m) : BitVec n :=
  BitVec.updateSubrange' bv start m bv'

def print_endline : String → Unit := fun _ => ()

/-- The `len` bits of `n` from bit `lo` up, in two's complement. -/
def get_slice_int (len : Nat) (n : Int) (lo : Nat) : BitVec len :=
  BitVec.extractLsb' lo len (BitVec.ofInt (lo + len + 1) n)

/-- A shift by a negative number goes the other way. -/
instance {w : Nat} : HShiftLeft (BitVec w) Int (BitVec w) where
  hShiftLeft b i :=
    match i with
    | .ofNat n => BitVec.shiftLeft b n
    | .negSucc n => BitVec.ushiftRight b (n + 1)

instance {w : Nat} : HShiftRight (BitVec w) Int (BitVec w) where
  hShiftRight b i := b <<< (- i)

/-! ## Integers -/

/-- CHANGED: a power of two in place of repeated doubling and halving, whose helper was copied
from Mathlib. Division rounds down. -/
def Int.shiftl (a : Int) (n : Int) : Int :=
  match n with
  | Int.ofNat n => a * 2 ^ n
  | Int.negSucc n => a / 2 ^ (n + 1)

/-- CHANGED: likewise. -/
def Int.shiftr (a : Int) (n : Int) : Int :=
  match n with
  | Int.ofNat n => a / 2 ^ n
  | Int.negSucc n => a * 2 ^ (n + 1)

/-! ## Loops -/

/-- `foreach (i from start to stop by step)`, up or down, both ends included. -/
structure IntRange where
  start : Int
  stop  : Int
  step  : Int
  step_pos : step ≠ 0

/-- OURS: the values in order, as a list, so a loop is Lean's own loop over a list. The original
was a recursion of its own, whose termination proof was copied from Mathlib. -/
def IntRange.values (r : IntRange) : List Int :=
  (List.range ((r.stop - r.start).fdiv r.step + 1).toNat).map fun (k : Nat) => r.start + k * r.step

instance {m : Type → Type} [Monad m] : ForIn m IntRange Int where
  forIn r := forIn r.values

/-! ## State, errors and undefined values -/

/-- The types `undefined` is used at. CHANGED: those no form uses are gone. -/
inductive Primitive where
  | bool
  | int
  | fin (n : Nat)
  | bitvector (n : Nat)

abbrev Primitive.reflect : Primitive → Type
  | bool => Bool
  | int => Int
  | fin n => Fin (n + 1)
  | bitvector n => BitVec n

/-- Where undefined values come from. -/
structure ChoiceSource where
  (α : Type)
  (nextState : Primitive → α → α)
  (choose : ∀ p : Primitive, α → p.reflect)

/-- CHANGED. The original's only source always answered false or 0, so a theorem said nothing of
other answers. Here the state holds every answer to come, so a theorem about all states covers
all of them. -/
def anyChoices : ChoiceSource where
  α := Nat → ∀ p : Primitive, p.reflect
  nextState _ answers := fun n => answers (n + 1)
  choose p answers := answers 0 p

/-- Why a run stopped. CHANGED: the reasons no form uses are gone. -/
inductive Error (ue : Type) where
  | Exit
  | Unreachable
  | Assertion (s : String)
  | User (e : ue)

/-- OURS: the type of what the functions Sail's output leaves external keep for themselves. -/
class Outside where
  State : Type

/-- The registers Sail's output declares itself, by name, and the undefined values to come.
CHANGED: `outside` replaces the original's memory, tags, cycle count and printed text. Sail's
output neither reads nor writes it. -/
structure SequentialState [Outside] {Register : Type} [DecidableEq Register] [Hashable Register]
    (RegisterType : Register → Type) (c : ChoiceSource) where
  regs : Std.ExtDHashMap Register RegisterType
  choiceState : c.α
  outside : Outside.State

/-- A program: from a state, a result and a new state, or an error. -/
abbrev PreSailM [Outside] {Register : Type} [DecidableEq Register] [Hashable Register]
    (RegisterType : Register → Type) (c : ChoiceSource) (ue : Type) :=
  EStateM (Error ue) (SequentialState RegisterType c)

/-- A program that may return early, with an `α`. CHANGED: the original could also catch errors. -/
abbrev PreSailME [Outside] {Register : Type} [DecidableEq Register] [Hashable Register]
    (RegisterType : Register → Type) (c : ChoiceSource) (ue α : Type) :=
  ExceptT α (PreSailM RegisterType c ue)

namespace PreSail
variable [Outside] {Register : Type} {RegisterType : Register → Type} [DecidableEq Register] [Hashable Register]
variable {c : ChoiceSource} {ue : Type}

def sailThrow {α : Type} (e : ue) : PreSailM RegisterType c ue α := EStateM.throw (.User e)

def choose (p : Primitive) : PreSailM RegisterType c ue p.reflect :=
  modifyGet
    (fun σ => (c.choose _ σ.choiceState, { σ with choiceState := c.nextState p σ.choiceState }))

def undefined_bool (_ : Unit) : PreSailM RegisterType c ue Bool := choose .bool

def undefined_int (_ : Unit) : PreSailM RegisterType c ue Int := choose .int

/-- CHANGED: `+ 1`, without which `high` itself could not come out. -/
def undefined_range (low high : Int) : PreSailM RegisterType c ue Int := do
  pure (low + (← choose .int) % (high - low + 1))

def undefined_bitvector (n : Nat) : PreSailM RegisterType c ue (BitVec n) := choose <| .bitvector n

/-- Any one of the listed values. -/
def internal_pick {α : Type} : List α → PreSailM RegisterType c ue α
  | [] => .error .Unreachable
  | (a :: as) => do
    let idx ← choose <| .fin (as.length)
    pure <| (a :: as).get idx

def writeReg (r : Register) (v : RegisterType r) : PreSailM RegisterType c ue PUnit :=
  modify fun s => { s with regs := s.regs.insert r v }

/-- An error if the register was never written. -/
def readReg (r : Register) : PreSailM RegisterType c ue (RegisterType r) := do
  let .some s := (← get).regs.get? r
    | throw .Unreachable
  pure s

/-- CHANGED: the name. `assert` has since become a keyword of Lean. -/
def sail_assert (p : Bool) (s : String) : PreSailM RegisterType c ue Unit :=
  if p then pure () else throw (.Assertion s)

def PreSailME.run {α : Type} (m : PreSailME RegisterType c ue α α) : PreSailM RegisterType c ue α := do
  match (← ExceptT.run m) with
    | .error e => pure e
    | .ok e => pure e

def PreSailME.throw {α β : Type} (e : α) : PreSailME RegisterType c ue α β := MonadExcept.throw e

end PreSail
end Sail

/-! ## A pure function that returns early -/

abbrev ExceptM (α : Type) := ExceptT α Id

def ExceptM.run {α : Type} (m : ExceptM α α) : α :=
  match (ExceptT.run m) with
    | .error e => e
    | .ok e => e

/-! ## The notation Sail's output is written in

Arithmetic on integers never wraps. CHANGED: a power's exponent is marked, and `+++`, which
later versions of Sail print for joining two vectors, is OURS. All of it is `scoped`, so that a file
which imports this without `open Sail` keeps Lean's own notation. -/

namespace Sail

scoped instance : HPow Int Int Int where
  hPow x n := x ^ n.nat!

scoped infixl:65 " +i "   => fun (x y : Int) => x + y
scoped infixl:65 " -i "   => fun (x y : Int) => x - y
scoped infixl:65 " ^i "   => fun (x y : Int) => x ^ y
scoped infixl:65 " *i "   => fun (x y : Int) => x * y
scoped notation:65 x:65 " +++ " y:66 => x ++ y

scoped notation:50 x "≤b" y => decide (x ≤ y)
scoped notation:50 x "<b" y => decide (x < y)
scoped notation:50 x "≥b" y => decide (x ≥ y)
scoped notation:50 x ">b" y => decide (x > y)

scoped macro "[" a:term ":" b:term ":" s:term "]i" : term =>
  `(({ start := $a, stop := $b, step := $s, step_pos := by decide } : Sail.IntRange))

end Sail
