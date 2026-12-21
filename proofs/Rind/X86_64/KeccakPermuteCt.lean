module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Taint
public import RindIsa.X86_64.KeccakPermute
@[expose] public section

open VG VG.X86_64 Rind.X86_64.KeccakPermute rind.x86_64.taint
namespace rind.x86_64.keccakPermute

/-- The state and table addresses and the stack pointer are public; no lane,
constant, stack or vector register contents are. -/
def Public (s t : Rind.X86_64.State) : Prop :=
  s.vg.gpr .rdi = t.vg.gpr .rdi ∧ s.vg.gpr .r8 = t.vg.gpr .r8 ∧ s.vg.gpr .rsp = t.vg.gpr .rsp

def entry : Taint := ⟨2 ^ 7 + 2 ^ 8 + 2 ^ 4, false, false, 0⟩

theorem agree {s t : Rind.X86_64.State} (h : Public s t) : Agree [] entry s t := by
  obtain ⟨hdi, h8, hsp⟩ := h
  refine Agree.of_agreeV ⟨fun r hr => ?_, fun hf => absurd hf (by decide),
    fun hf => absurd hf (by decide), fun _ hn => absurd hn (by simp)⟩ rfl
  cases r <;> first | assumption | exact absurd hr (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem checked : (check [] prog entry).isSome = true := by decide +kernel

/-- The rounds' addresses and branches depend only on the public pointers. -/
theorem constant_time (Pre : Rind.X86_64.State → Prop) :
    ConstantTime Rind.X86_64.isa Pre Public prog := by
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp checked
  exact fun s₁ s₂ t₁ t₂ s₁' s₂' _ _ hp e₁ e₂ =>
    constantTime_of_check h s₁ s₂ t₁ t₂ s₁' s₂' trivial trivial (agree hp) e₁ e₂

end rind.x86_64.keccakPermute

/-- info: 'rind.x86_64.keccakPermute.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.keccakPermute.constant_time
