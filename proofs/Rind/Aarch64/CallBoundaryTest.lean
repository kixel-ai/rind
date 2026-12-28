module
import all Rind.Aarch64.Boundary.AesGcm
public import Rind.Aarch64.Abi.AesGcmShort
public import Rind.Aarch64.Boundary
public import Rind.Aarch64.Aapcs64ResultProof
@[expose] public section

/-! `#check_spec_boundary` refuses a witness that names no loaded machine, or that rests on its own rule. -/

open ArmPilot.Routine rind.aarch64.aapcs64

namespace rind.aarch64.boundary.test

/-- Without one the run reaches every exit, so a rule may pick any result. -/
theorem vacuous {c s} (unloaded : ¬ rind.abi.Represents.state SailRun c s) (t u) :
    SailRun c s t u := fun loaded related syms => (unloaded ⟨_, _, loaded, related, syms⟩).elim

theorem possible {α} {c : Call α} (h : AesGcmShortLinked c) : rind.abi.Possible c := by
  cases h <;> exact CallDesc.possible_with

theorem stateOnly {α} {c : Call α} (h : AesGcmShortLinked c) :
    (∃ s, c.entry s) ∧ ∀ s u, c.entry s → c.frame s u → ∃ r, c.output s u r :=
  ⟨(possible h).1.imp fun _ s => s.1, (possible h).2⟩

/--
error: rind.aarch64.boundary.test.stateOnly shows
  ∀ {α : Type} {c : Call α},
    AesGcmShortLinked c → (∃ s, c.entry s) ∧ ∀ (s u : Running), c.entry s → c.frame s u → ∃ r, c.output s u r
not that every call is possible,
  ∀ {α : Type} {c : Call α}, AesGcmShortLinked c → abi.Possible c
-/
#guard_msgs in
#check_spec_boundary rind.aarch64.aapcs64_call.aesgcmshort using stateOnly
  timed [rind.aarch64.gcmShort.seal128, rind.aarch64.gcmShort.open128, rind.aarch64.gcmShort.seal192,
    rind.aarch64.gcmShort.open192, rind.aarch64.gcmShort.seal256, rind.aarch64.gcmShort.open256]

/-- A theorem that rests on the rule it is named for shows nothing. -/
theorem circular {α} {c : Call α} (h : AesGcmShortLinked c) : rind.abi.Possible c :=
  have _ := rind.aarch64.aapcs64_call.aesgcmshort h
  possible h

/-- error: rind.aarch64.boundary.test.circular rests on the axiom rind.aarch64.aapcs64_call.aesgcmshort -/
#guard_msgs in
#check_spec_boundary rind.aarch64.aapcs64_call.aesgcmshort using circular
  timed [rind.aarch64.gcmShort.seal128, rind.aarch64.gcmShort.open128, rind.aarch64.gcmShort.seal192,
    rind.aarch64.gcmShort.open192, rind.aarch64.gcmShort.seal256, rind.aarch64.gcmShort.open256]

end rind.aarch64.boundary.test
