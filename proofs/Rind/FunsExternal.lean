module
public import Aeneas
public meta import Rind.HypothesisWitness
@[expose] public section
open Aeneas Aeneas.Std

/-- `getrandom`'s error. -/
opaque getrandom.error.Error : Type

/-- The status and bytes written through a borrowed buffer of length `n`. -/
abbrev getrandom.Draw (n : Nat) :=
  core.result.Result Unit getrandom.error.Error × { out : Slice Std.U8 // out.length = n }

/-- The system source chooses the status and contents of the borrowed buffer. -/
@[rind_external]
opaque getrandom.fillBorrowed (s : Slice Std.U8) : Result (getrandom.Draw s.length)
