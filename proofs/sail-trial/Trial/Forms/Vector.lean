module
public import Trial.Forms.VectorArith
public import Trial.Forms.VectorShift
public import Trial.Forms.VectorMove
public import Trial.Forms.VectorLogic
public import Trial.Forms.VectorHash
public import Trial.Forms.VectorRounds
public import Trial.Forms.VectorAes
public import Trial.Forms.VectorSum
public import Trial.Forms.VectorRev
public import Trial.Forms.VectorInsert
public import Trial.Forms.VectorDouble
public import Trial.Forms.VectorNarrow
public import Trial.Forms.VectorTable
public import Trial.Forms.VectorXar
@[expose] public section

/-! Every form on vector registers. -/

namespace Trial
open Armv9

def isVector (f : ArmPilot.Fields) : Bool :=
  match f with
  | .insE .. | .xar .. => true
  | _ => isArith f || isShift f || isElementMove f || isPermute f || isLogic f || isHash f || isRounds f || isAes f || isSum f || isRev f || isDouble f || isNarrow f || isTable f

theorem vector [Hooks] [El0] : ∀ f, isVector f → Form f := by
  intro f h
  unfold isVector at h
  split at h
  · exact insE
  · exact xar
  · simp only [Bool.or_eq_true] at h
    rcases h with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
    · exact arith f h
    · exact shift f h
    · exact elementMove f h
    · exact permute f h
    · exact logic f h
    · exact hash f h
    · exact roundForms f h
    · exact aes f h
    · exact sum f h
    · exact rev f h
    · exact double f h
    · exact narrow f h
    · exact table f h

end Trial
