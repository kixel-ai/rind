import Rind.Aarch64.CompareBridge

open ArmPilot.Routine Rind.AArch64.Compare
open rind.aarch64.compare

/-- Weaken the actual postcondition so it additionally permits a write to x6. -/
structure LoosePost (s s' : rind.aarch64.asm.S) : Prop where
  frame : rind.aarch64.asm.Frame s s' [] (.x6 :: clobbers)
  mem : s'.vg.mem = s.vg.mem
  bound : (s'.vg.gpr .x3).toNat < 256
  equal : (s'.vg.gpr .x3).toNat % 256 = 0 ↔ prefixAt s .x0 (count s) = prefixAt s .x1 (count s)

theorem looseFrame :
    (∀ s, Pre s → ∃ t s', SailBlock bytes s t s' ∧ LoosePost s s') ∧
      SailBlockCT bytes Pre Pub ∧ ∃ s, Pre s := by
  obtain ⟨functional, ct, witness⟩ := ct_compare_bytes_sail
  refine ⟨?_, ct, witness⟩
  intro s pre
  obtain ⟨t, s', run, post⟩ := functional s pre
  exact ⟨t, s', run, post.frame.mono (fun _ h => h) (fun _ h => .tail _ h), post.mem, post.bound, post.equal⟩

theorem missingWitness :
    (∀ s, Pre s → ∃ t s', SailBlock bytes s t s' ∧ Post s s') ∧ SailBlockCT bytes Pre Pub :=
  ⟨ct_compare_bytes_sail.1, ct_compare_bytes_sail.2.1⟩

theorem unrelatedWitness :
    (∀ s, Pre s → ∃ t s', SailBlock bytes s t s' ∧ Post s s') ∧
      SailBlockCT bytes Pre Pub ∧ ∃ _s : rind.aarch64.asm.S, True := by
  obtain ⟨functional, ct, s, _⟩ := ct_compare_bytes_sail
  exact ⟨functional, ct, s, trivial⟩

theorem unrelatedConstantTime :
    (∀ s, Pre s → ∃ t s', SailBlock bytes s t s' ∧ Post s s') ∧
      SailBlockCT bytes (fun _ => False) Pub ∧ ∃ s, Pre s :=
  ⟨ct_compare_bytes_sail.1,
    by intro _ _ _ _ _ _ _ impossible; exact impossible.elim,
    ct_compare_bytes_sail.2.2⟩

/-- A public relation no pair of states meets makes any program constant time. -/
theorem vacuousPublic :
    (∀ s, Pre s → ∃ t s', SailBlock bytes s t s' ∧ Post s s') ∧
      SailBlockCT bytes Pre (fun _ _ => False) ∧ ∃ s, Pre s :=
  ⟨ct_compare_bytes_sail.1,
    by intro _ _ _ _ _ _ _ _ _ impossible; exact impossible.elim,
    ct_compare_bytes_sail.2.2⟩

theorem modelLeakage :
    (∀ s, Pre s → ∃ t s', SailBlock bytes s t s' ∧ Post s s') ∧
      VG.ConstantTime Rind.AArch64.isa Pre Pub bytes ∧ ∃ s, Pre s :=
  ⟨ct_compare_bytes_sail.1, ct_compare_bytes_correct.2⟩

#assembly_axiom "../.tmp/prove/assembly-axioms/loose-frame.lean"
  "Rind.Aarch64.CompareBridge" "rejected"
  "rind::low::aarch64::cpu::ct_compare_bytes"
  looseFrame rind.aarch64.low.aarch64.cpu.ct_compare_bytes _
  (rind.aarch64.compare.bytesBinding .x0 .x1 .x2 .x3 .x3)

#assembly_axiom "../.tmp/prove/assembly-axioms/missing-byte-registration.lean"
  "Rind.Aarch64.CompareBridge" "rejected"
  "rind::low::aarch64::cpu::unregistered"
  rind.aarch64.compare.ct_compare_bytes_sail rind.aarch64.low.aarch64.cpu.ct_compare_bytes _
  (rind.aarch64.compare.bytesBinding .x0 .x1 .x2 .x3 .x3)

#assembly_axiom "../.tmp/prove/assembly-axioms/wrong-byte-program.lean"
  "Rind.Aarch64.CompareBridge" "rejected"
  "rind::low::aarch64::cpu::ct_compare_16"
  rind.aarch64.compare.ct_compare_bytes_sail rind.aarch64.low.aarch64.cpu.ct_compare_bytes _
  (rind.aarch64.compare.bytesBinding .x0 .x1 .x2 .x3 .x3)

#assembly_axiom "../.tmp/prove/assembly-axioms/missing-witness.lean"
  "Rind.Aarch64.CompareBridge" "rejected"
  "rind::low::aarch64::cpu::ct_compare_bytes"
  missingWitness rind.aarch64.low.aarch64.cpu.ct_compare_bytes _
  (rind.aarch64.compare.bytesBinding .x0 .x1 .x2 .x3 .x3)

#assembly_axiom "../.tmp/prove/assembly-axioms/unrelated-witness.lean"
  "Rind.Aarch64.CompareBridge" "rejected"
  "rind::low::aarch64::cpu::ct_compare_bytes"
  unrelatedWitness rind.aarch64.low.aarch64.cpu.ct_compare_bytes _
  (rind.aarch64.compare.bytesBinding .x0 .x1 .x2 .x3 .x3)

#assembly_axiom "../.tmp/prove/assembly-axioms/unrelated-constant-time.lean"
  "Rind.Aarch64.CompareBridge" "rejected"
  "rind::low::aarch64::cpu::ct_compare_bytes"
  unrelatedConstantTime rind.aarch64.low.aarch64.cpu.ct_compare_bytes _
  (rind.aarch64.compare.bytesBinding .x0 .x1 .x2 .x3 .x3)

#assembly_axiom "../.tmp/prove/assembly-axioms/vacuous-public.lean"
  "Rind.Aarch64.CompareBridge" "rejected"
  "rind::low::aarch64::cpu::ct_compare_bytes"
  vacuousPublic rind.aarch64.low.aarch64.cpu.ct_compare_bytes _
  (rind.aarch64.compare.bytesBinding .x0 .x1 .x2 .x3 .x3)

#assembly_axiom "../.tmp/prove/assembly-axioms/wrong-register.lean"
  "Rind.Aarch64.CompareBridge" "rejected"
  "rind::low::aarch64::cpu::ct_compare_bytes"
  rind.aarch64.compare.ct_compare_bytes_sail rind.aarch64.low.aarch64.cpu.ct_compare_bytes _
  (rind.aarch64.compare.bytesBinding .x1 .x0 .x2 .x3 .x3)

#assembly_axiom "../.tmp/prove/assembly-axioms/wrong-result.lean"
  "Rind.Aarch64.CompareBridge" "rejected"
  "rind::low::aarch64::cpu::ct_compare_bytes"
  rind.aarch64.compare.ct_compare_bytes_sail rind.aarch64.low.aarch64.cpu.ct_compare_bytes _
  (rind.aarch64.compare.bytesBinding .x0 .x1 .x2 .x3 .x4)

-- A theorem about RindIsa's `Exec` cannot stand in for Arm's Sail model.
#assembly_axiom "../.tmp/prove/assembly-axioms/model-execution.lean"
  "Rind.Aarch64.CompareBridge" "rejected"
  "rind::low::aarch64::cpu::ct_compare_bytes"
  rind.aarch64.compare.ct_compare_bytes_correct rind.aarch64.low.aarch64.cpu.ct_compare_bytes _
  (rind.aarch64.compare.bytesBinding .x0 .x1 .x2 .x3 .x3)

-- Neither can a leakage claim over `Exec`'s traces.
#assembly_axiom "../.tmp/prove/assembly-axioms/model-leakage.lean"
  "Rind.Aarch64.CompareBridge" "rejected"
  "rind::low::aarch64::cpu::ct_compare_bytes"
  modelLeakage rind.aarch64.low.aarch64.cpu.ct_compare_bytes _
  (rind.aarch64.compare.bytesBinding .x0 .x1 .x2 .x3 .x3)

-- The closed linkage table must itself reject a swapped ABI register, even
-- before the proof generator checks the wrapper against its source theorem.
def wrongLinkage := assembly_call% "rind::low::aarch64::cpu::ct_compare_bytes"
  rind.aarch64.low.aarch64.cpu.ct_compare_bytes _
  (rind.aarch64.compare.bytesBinding .x1 .x0 .x2 .x3 .x3)
