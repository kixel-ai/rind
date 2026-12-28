import RindIsa.Proven.AArch64.Bignum
import RindIsa.Proven.AArch64.ChaCha20Poly1305
import Rind.Aarch64.ChaCha20Poly1305Binding
import Rind.Aarch64.ChaCha20Poly1305Sail
import Rind.Aarch64.CompareSail

open VG VG.AArch64 Rind.AArch64.ChaCha20Poly1305 rind.spec
open rind.aarch64.chacha20poly1305asm ArmPilot.Routine
open rind (memoryBytes)

/-- Weaken the actual postcondition so it additionally permits writes into the shared AAD. -/
structure LoosePost (s s' : Rind.AArch64.State) : Prop where
  ct : (memoryBytes s'.vg.mem (s.vg.gpr .x0) (s.vg.gpr .x2).toNat, memoryBytes s'.vg.mem (s.vg.gpr .x5) 16) =
    chacha20poly1305.seal (keyIn s) (nonceIn s) (aadIn s) (msgIn s)
  mem : ∀ a, ¬ (bufR s).Contains a 1 → ¬ (tagR s).Contains a 1 → ¬ (frameR s).Contains a 1 →
    ¬ (adR s).Contains a 1 → s'.vg.mem a = s.vg.mem a
  abi : VG.AArch64.abiPreserved s.vg s'.vg
  x29 : s'.x29 = s.x29

theorem looseFrame :
    (∀ s, Pre s → ∃ t s', SailRun sealProg s t s' ∧ LoosePost s s') ∧
      SailCT sealProg Pre Pub ∧ ∃ s, Pre s := by
  obtain ⟨functional, ct, witness⟩ := seal_sail
  refine ⟨?_, ct, witness⟩
  intro s pre
  obtain ⟨t, s', run, post⟩ := functional s pre
  exact ⟨t, s', run, post.ct, fun a h₁ h₂ h₃ _ => post.mem a h₁ h₂ h₃, post.abi, post.x29⟩

theorem missingWitness :
    (∀ s, Pre s → ∃ t s', SailRun sealProg s t s' ∧ SealPost s s') ∧
      SailCT sealProg Pre Pub :=
  ⟨seal_sail.1, seal_sail.2.1⟩

theorem unrelatedWitness :
    (∀ s, Pre s → ∃ t s', SailRun sealProg s t s' ∧ SealPost s s') ∧
      SailCT sealProg Pre Pub ∧ ∃ _s : Rind.AArch64.State, True := by
  obtain ⟨functional, ct, s, _⟩ := seal_sail
  exact ⟨functional, ct, s, trivial⟩

theorem unrelatedConstantTime :
    (∀ s, Pre s → ∃ t s', SailRun sealProg s t s' ∧ SealPost s s') ∧
      SailCT sealProg (fun _ => False) Pub ∧ ∃ s, Pre s :=
  ⟨seal_sail.1,
    by intro _ _ _ _ _ _ _ impossible; exact impossible.elim,
    seal_sail.2.2⟩

/-- A public relation no pair of states meets makes any program constant time. -/
theorem vacuousPublic :
    (∀ s, Pre s → ∃ t s', SailRun sealProg s t s' ∧ SealPost s s') ∧
      SailCT sealProg Pre (fun _ _ => False) ∧ ∃ s, Pre s :=
  ⟨seal_sail.1,
    by intro _ _ _ _ _ _ _ _ _ impossible; exact impossible.elim,
    seal_sail.2.2⟩

#assembly_axiom "../.tmp/prove/assembly-axioms/loose-frame.lean"
  "Rind.Aarch64.ChaCha20Poly1305Binding" "rejected"
  "rind::low::aarch64::chacha20poly1305::chacha20_poly1305_seal"
  looseFrame rind.aarch64.chacha20poly1305binding.sealCall inout
  (rind.aarch64.chacha20poly1305binding.binding .x0 .x1 .x2 .x3 .x4 .x5 32 36)

#assembly_axiom "../.tmp/prove/assembly-axioms/missing-byte-registration.lean"
  "Rind.Aarch64.ChaCha20Poly1305Binding" "rejected"
  "rind::low::aarch64::chacha20poly1305::unregistered"
  rind.aarch64.chacha20poly1305asm.seal_sail rind.aarch64.chacha20poly1305binding.sealCall inout
  (rind.aarch64.chacha20poly1305binding.binding .x0 .x1 .x2 .x3 .x4 .x5 32 36)

#assembly_axiom "../.tmp/prove/assembly-axioms/wrong-byte-program.lean"
  "Rind.Aarch64.CompareSail" "rejected"
  "rind::low::aarch64::bignum_eq::bignum_eq"
  rind.aarch64.compare.ct_compare_16_sail rind.aarch64.chacha20poly1305binding.sealCall inout
  (rind.aarch64.chacha20poly1305binding.binding .x0 .x1 .x2 .x3 .x4 .x5 32 36)

#assembly_axiom "../.tmp/prove/assembly-axioms/wrong-output.lean"
  "Rind.Aarch64.ChaCha20Poly1305Binding" "rejected"
  "rind::low::aarch64::chacha20poly1305::chacha20_poly1305_seal"
  rind.aarch64.chacha20poly1305asm.seal_sail rind.aarch64.chacha20poly1305binding.sealCall nonce
  (rind.aarch64.chacha20poly1305binding.binding .x0 .x1 .x2 .x3 .x4 .x5 32 36)

#assembly_axiom "../.tmp/prove/assembly-axioms/missing-witness.lean"
  "Rind.Aarch64.ChaCha20Poly1305Binding" "rejected"
  "rind::low::aarch64::chacha20poly1305::chacha20_poly1305_seal"
  missingWitness rind.aarch64.chacha20poly1305binding.sealCall inout
  (rind.aarch64.chacha20poly1305binding.binding .x0 .x1 .x2 .x3 .x4 .x5 32 36)

#assembly_axiom "../.tmp/prove/assembly-axioms/unrelated-witness.lean"
  "Rind.Aarch64.ChaCha20Poly1305Binding" "rejected"
  "rind::low::aarch64::chacha20poly1305::chacha20_poly1305_seal"
  unrelatedWitness rind.aarch64.chacha20poly1305binding.sealCall inout
  (rind.aarch64.chacha20poly1305binding.binding .x0 .x1 .x2 .x3 .x4 .x5 32 36)

#assembly_axiom "../.tmp/prove/assembly-axioms/unrelated-constant-time.lean"
  "Rind.Aarch64.ChaCha20Poly1305Binding" "rejected"
  "rind::low::aarch64::chacha20poly1305::chacha20_poly1305_seal"
  unrelatedConstantTime rind.aarch64.chacha20poly1305binding.sealCall inout
  (rind.aarch64.chacha20poly1305binding.binding .x0 .x1 .x2 .x3 .x4 .x5 32 36)

#assembly_axiom "../.tmp/prove/assembly-axioms/vacuous-public.lean"
  "Rind.Aarch64.ChaCha20Poly1305Binding" "rejected"
  "rind::low::aarch64::chacha20poly1305::chacha20_poly1305_seal"
  vacuousPublic rind.aarch64.chacha20poly1305binding.sealCall inout
  (rind.aarch64.chacha20poly1305binding.binding .x0 .x1 .x2 .x3 .x4 .x5 32 36)

#assembly_axiom "../.tmp/prove/assembly-axioms/nonscalar.lean"
  "Rind.Aarch64.ChaCha20Poly1305Binding" "rejected"
  "rind::low::aarch64::chacha20poly1305::chacha20_poly1305_seal"
  rind.aarch64.chacha20poly1305asm.seal_sail rind.aarch64.chacha20poly1305binding.sealCall _
  (rind.aarch64.chacha20poly1305binding.binding .x0 .x1 .x2 .x3 .x4 .x5 32 36)

#assembly_axiom "../.tmp/prove/assembly-axioms/wrong-register.lean"
  "Rind.Aarch64.ChaCha20Poly1305Binding" "rejected"
  "rind::low::aarch64::chacha20poly1305::chacha20_poly1305_seal"
  rind.aarch64.chacha20poly1305asm.seal_sail rind.aarch64.chacha20poly1305binding.sealCall inout
  (rind.aarch64.chacha20poly1305binding.binding .x1 .x0 .x2 .x3 .x4 .x5 32 36)

#assembly_axiom "../.tmp/prove/assembly-axioms/wrong-offset.lean"
  "Rind.Aarch64.ChaCha20Poly1305Binding" "rejected"
  "rind::low::aarch64::chacha20poly1305::chacha20_poly1305_seal"
  rind.aarch64.chacha20poly1305asm.seal_sail rind.aarch64.chacha20poly1305binding.sealCall inout
  (rind.aarch64.chacha20poly1305binding.binding .x0 .x1 .x2 .x3 .x4 .x5 32 40)

-- A theorem about RindIsa's `Exec` cannot stand in for Arm's Sail model.
#assembly_axiom "../.tmp/prove/assembly-axioms/model-execution.lean"
  "Rind.Aarch64.ChaCha20Poly1305Binding" "rejected"
  "rind::low::aarch64::chacha20poly1305::chacha20_poly1305_seal"
  rind.aarch64.chacha20poly1305asm.seal_correct rind.aarch64.chacha20poly1305binding.sealCall inout
  (rind.aarch64.chacha20poly1305binding.binding .x0 .x1 .x2 .x3 .x4 .x5 32 36)

theorem modelLeakage :
    (∀ s, Pre s → ∃ t s', SailRun sealProg s t s' ∧ SealPost s s') ∧
      ConstantTime Rind.AArch64.isa Pre Pub sealProg ∧ ∃ s, Pre s :=
  ⟨seal_sail.1, seal_correct.2⟩

-- Neither can a leakage claim over `Exec`'s traces.
#assembly_axiom "../.tmp/prove/assembly-axioms/model-leakage.lean"
  "Rind.Aarch64.ChaCha20Poly1305Binding" "rejected"
  "rind::low::aarch64::chacha20poly1305::chacha20_poly1305_seal"
  modelLeakage rind.aarch64.chacha20poly1305binding.sealCall inout
  (rind.aarch64.chacha20poly1305binding.binding .x0 .x1 .x2 .x3 .x4 .x5 32 36)

-- The closed linkage table must itself reject a swapped ABI register, even
-- before the proof generator checks the wrapper against its source theorem.
def wrongLinkage := assembly_call% "rind::low::aarch64::chacha20poly1305::chacha20_poly1305_seal"
  rind.aarch64.chacha20poly1305binding.sealCall inout
  (rind.aarch64.chacha20poly1305binding.binding .x1 .x0 .x2 .x3 .x4 .x5 32 36)
