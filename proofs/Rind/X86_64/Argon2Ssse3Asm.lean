module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Argon2Avx2Asm
public import RindIsa.X86_64.Argon2Ssse3
@[expose] public section

open VG VG.X86_64 Rind.X86_64.Argon2Ssse3 rind.x86_64.taint
namespace rind.x86_64.argon2ssse3asm

open Rind.X86_64.Argon2Avx2 (rot24Name rot16Name)
open rind.x86_64.argon2avx2asm (start Public agree)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem checked : (check [rot24Name, rot16Name] prog start).isSome = true := by decide +kernel

/-- The entire compression program has the same address and branch trace for
any two inputs at the same public addresses in the same output mode. -/
theorem constant_time : ConstantTime Rind.X86_64.isa (fun _ => True) Public prog := by
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp checked
  exact fun s₁ s₂ t₁ t₂ s₁' s₂' p₁ p₂ hp e₁ e₂ =>
    constantTime_of_check h s₁ s₂ t₁ t₂ s₁' s₂' p₁ p₂ (agree hp) e₁ e₂

end rind.x86_64.argon2ssse3asm

/-- info: 'rind.x86_64.argon2ssse3asm.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.argon2ssse3asm.constant_time
