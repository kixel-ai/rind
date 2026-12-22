module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
import all ArmPilot.Scope
public import Rind.Aarch64.Argon2Correct
public import Rind.Aarch64.Argon2Ct
public import Rind.Aarch64.SailCall
@[expose] public section

/-!
# The Argon2 compressors on Arm's Sail model

Both programs are call-free, use only forms ArmPilot refines and follow
the generic layout, so their loaded words alone lift the model's result,
frame and leakage to the machine's own runs through RET.
-/

open VG VG.AArch64 Rind.AArch64.Argon2 ArmPilot ArmPilot.Routine rind.aarch64.asm
open rind.argon2.low.generic.argon2
namespace rind.aarch64.argon2

theorem fits (sha : Bool) : placed (prog sha) := by cases sha <;> decide +kernel
theorem supported (sha : Bool) : supportedCode (prog sha) := by cases sha <;> decide +kernel
theorem flat (sha : Bool) : callFree (prog sha) := by cases sha <;> decide +kernel

/-- The frame and the compressed block a call leaves. -/
def Post (sha : Bool) (x y : Argon2Block) (out : Option Argon2Block) (s t : S) : Prop :=
  (invocation sha x y out).frame s t ∧ bytes t.vg.mem (s.vg.gpr .x0) (result x y out)

/-- Every loaded machine related to an entry runs to its entry link with the
compressed block and frame. Entries with equal pointers, output mode and
stack pointer fetch the same PCs and data addresses, whatever their blocks. -/
theorem sail (sha : Bool) :
    (∀ x y out s, Layout sha x y out s → ∃ tr t, SailRun (prog sha) s tr t ∧ Post sha x y out s t) ∧
    ∀ {im : Image} {a b : Machine} {x y out s x' y' out' s'}, LoadedCode im (prog sha) a.pc → b.pc = a.pc →
      Layout sha x y out s → Layout sha x' y' out' s' → taint.Agree [] ⟨0xf, false⟩ s s' →
      RindRelated s a → RindRelated s' b → s.vg.syms = im.symbols → s'.vg.syms = im.symbols →
      Paired im.Runs a b (Post sha x y out s) (Post sha x' y' out' s') := by
  constructor
  · intro x y out s h
    obtain ⟨tr, t, run, post⟩ := correct h
    exact ⟨tr, t, sailRun (fits sha) (supported sha) (flat sha) run (post.1.1.1 .x30 (by decide)), post⟩
  · intro im a b x y out s x' y' out' s' loaded pc h h' pub rel rel' sym sym'
    obtain ⟨_, _, run, post⟩ := correct h
    obtain ⟨_, _, run', post'⟩ := correct h'
    obtain rfl := constant_time sha _ _ _ _ _ _ trivial trivial pub run run'
    exact loaded.paired (fits sha) (supported sha) (flat sha) run run'
      (post.1.1.1 .x30 (by decide)) (post'.1.1.1 .x30 (by decide)) pc rel rel' sym sym' post post'

end rind.aarch64.argon2
