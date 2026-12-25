module
public import Rind.Aarch64.Abi
public import Rind.Aarch64.CallBoundary
public import Rind.Aarch64.Aapcs64ResultProof
public import Rind.Aarch64.SailCallLayout
@[expose] public section

/-! `#check_spec_boundary` refuses a witness that names no loaded machine, or that rests on its own rule, and a
rule over a run relation that holds without a machine. -/

open ArmPilot.Routine rind.aarch64.aapcs64

namespace rind.aarch64.boundary.test

theorem possible {α} {c : Call α} (h : AesGcmLinked c) : rind.abi.Possible c := by
  cases h <;> exact CallDesc.possible_with

theorem stateOnly {α} {c : Call α} (h : AesGcmLinked c) :
    (∃ s, c.entry s) ∧ ∀ s u, c.entry s → c.frame s u → ∃ r, c.output s u r :=
  ⟨(possible h).1.imp fun _ s => s.1, (possible h).2⟩

/--
error: rind.aarch64.boundary.test.stateOnly shows
  ∀ {α : Type} {c : Call α},
    AesGcmLinked c → (∃ s, c.entry s) ∧ ∀ (s u : Running), c.entry s → c.frame s u → ∃ r, c.output s u r
not that every call is possible,
  ∀ {α : Type} {c : Call α}, AesGcmLinked c → abi.Possible c
-/
#guard_msgs in
#check_spec_boundary rind.aarch64.aapcs64_call.aesgcm using stateOnly

/-- A theorem that rests on the rule it is named for shows nothing. -/
theorem circular {α} {c : Call α} (h : AesGcmLinked c) : rind.abi.Possible c :=
  have _ := rind.aarch64.aapcs64_call.aesgcm h
  possible h

/-- error: rind.aarch64.boundary.test.circular rests on the axiom rind.aarch64.aapcs64_call.aesgcm -/
#guard_msgs in
#check_spec_boundary rind.aarch64.aapcs64_call.aesgcm using circular

/-- At a state that no loaded machine has, `SailRun` reaches every exit, so a rule may pick any result. -/
theorem vacuous {c : VG.Prog Rind.AArch64.isa} {s} (unloaded : ¬ ∃ (im : ArmPilot.Routine.Image) (a : ArmPilot.Machine),
    LoadedCode im c a.pc ∧ ArmPilot.RindRelated s a ∧ s.vg.syms = im.symbols) (t u) :
    SailRun c s t u := fun loaded related syms => (unloaded ⟨_, _, loaded, related, syms⟩).elim

inductive OverSailRun : {α : Type} →
    rind.abi.Invocation Rind.AArch64.State (List VG.Leak) α (VG.Prog Rind.AArch64.isa) SailRun → Prop
def SailRunRule : Prop :=
  ∀ {α} {c : rind.abi.Invocation _ _ α _ SailRun}, OverSailRun c → rind.abi.Sound c

/--
error: no `rind.abi.Represents` instance for SailRun: fix rind.aarch64.boundary.test.SailRunRule to one run relation and say which entry states it describes
-/
#guard_msgs in
#check_spec_boundary SailRunRule using vacuous

end rind.aarch64.boundary.test
