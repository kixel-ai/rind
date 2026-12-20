module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Taint
public import RindIsa.X86_64.Argon2Avx2
@[expose] public section

open VG VG.X86_64 Rind.X86_64.Argon2Avx2 rind.x86_64.taint
namespace rind.x86_64.argon2avx2asm

/-- The three block pointers, output mode, stack pointer and mask addresses
are public. No input, output, stack or vector register contents are public. -/
def Public (s t : Rind.X86_64.State) : Prop :=
  s.vg.gpr .rdi = t.vg.gpr .rdi ∧ s.vg.gpr .rsi = t.vg.gpr .rsi ∧
  s.vg.gpr .rdx = t.vg.gpr .rdx ∧ s.vg.gpr .rcx = t.vg.gpr .rcx ∧
  s.vg.gpr .rsp = t.vg.gpr .rsp ∧
  s.vg.syms rot24Name = t.vg.syms rot24Name ∧ s.vg.syms rot16Name = t.vg.syms rot16Name

def start : Taint := ⟨2 ^ 7 + 2 ^ 6 + 2 ^ 2 + 2 ^ 1 + 2 ^ 4, false, false, 0⟩

theorem agree {s t : Rind.X86_64.State} (h : Public s t) :
    Agree [rot24Name, rot16Name] start s t := by
  obtain ⟨hdi, hsi, hdx, hcx, hsp, h24, h16⟩ := h
  refine Agree.of_agreeV ⟨fun r hr => ?_, fun hf => absurd hf (by decide),
    fun hf => absurd hf (by decide), fun n hn => ?_⟩ rfl
  · cases r <;> first | assumption | exact absurd hr (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;> assumption

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem checked : (check [rot24Name, rot16Name] prog start).isSome = true := by decide +kernel

/-- The entire compression program has the same address and branch trace for
any two inputs at the same public addresses in the same output mode. -/
theorem constant_time : ConstantTime Rind.X86_64.isa (fun _ => True) Public prog := by
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp checked
  exact fun s₁ s₂ t₁ t₂ s₁' s₂' p₁ p₂ hp e₁ e₂ =>
    constantTime_of_check h s₁ s₂ t₁ t₂ s₁' s₂' p₁ p₂ (agree hp) e₁ e₂

end rind.x86_64.argon2avx2asm

/-- info: 'rind.x86_64.argon2avx2asm.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.argon2avx2asm.constant_time
