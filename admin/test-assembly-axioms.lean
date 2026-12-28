import RindIsa.Proven.AArch64.Bignum
import RindIsa.Proven.AArch64.ChaCha20Poly1305
import Rind.AssemblyAxiom
import Rind.BytesLayout
import Rind.Aarch64.ChaCha20.Funs
import Rind.Aarch64.ChaCha20Poly1305Layout
import Rind.Aarch64.ChaCha20Poly1305Sail
import Rind.Aarch64.CompareSail
import Rind.Aarch64.SailCallLayout

open Aeneas Aeneas.Std Rind.AssemblyAxiom VG VG.AArch64 Rind.AArch64.ChaCha20Poly1305 rind.spec
open rind.aarch64.chacha20poly1305asm ArmPilot.Routine
open rind (memoryBytes)

def testSealCall (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) :=
  rind.aarch64.chacha20.low.aarch64.chacha20poly1305.seal_aws_lc key nonce aad inout

def testBinding (outReg inReg lenReg aadReg aadLenReg dataReg : Reg) (counterAt nonceAt : Nat)
    (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (s s' : Rind.AArch64.State) (r : Std.Array U8 16#usize × Slice U8) : Binding :=
  let buf : Region := ⟨s.vg.gpr outReg, (s.vg.gpr lenReg).toNat⟩
  let ad : Region := ⟨s.vg.gpr aadReg, (s.vg.gpr aadLenReg).toNat⟩
  let data : Region := ⟨s.vg.gpr dataReg, 48⟩
  let tag : Region := ⟨s.vg.gpr dataReg, 16⟩
  let consts : Region := ⟨s.vg.syms constsName, 64⟩
  let frame : Region := ⟨s.vg.sp - 64#64, 64⟩
  { entry := [s.vg.gpr inReg = s.vg.gpr outReg,
      s.vg.mem.read (s.vg.gpr dataReg + BitVec.ofNat 64 counterAt) 4 = 0, s.vg.sp.toNat % 16 = 0,
      s.vg.rd = [ad, consts], s.vg.wr = [buf, data, frame],
      ∀ a ∈ [buf, ad, data, consts], a.Disjoint frame,
      ∀ a ∈ [data, consts], buf.Disjoint a,
      ConstsAt s.vg.mem (s.vg.syms constsName)]
    frame := [∀ a, ¬ buf.Contains a 1 → ¬ tag.Contains a 1 → ¬ frame.Contains a 1 →
        s'.vg.mem a = s.vg.mem a,
      abiPreserved s.vg s'.vg, s'.x29 = s.x29]
    reads := [⟨Nat, (s.vg.gpr .x4).toNat, (s.vg.gpr aadLenReg).toNat, aad.length⟩,
      ⟨Nat, (s.vg.gpr .x2).toNat, (s.vg.gpr lenReg).toNat, inout.length⟩,
      ⟨List (BitVec 8), keyIn s, memoryBytes s.vg.mem (s.vg.gpr dataReg) 32, bvs key.val⟩,
      ⟨List (BitVec 8), nonceIn s, memoryBytes s.vg.mem (s.vg.gpr dataReg + BitVec.ofNat 64 nonceAt) 12,
        bvs nonce.val⟩,
      ⟨List (BitVec 8), aadIn s, memoryBytes s.vg.mem (s.vg.gpr aadReg) (s.vg.gpr aadLenReg).toNat, bvs aad.val⟩,
      ⟨List (BitVec 8), msgIn s, memoryBytes s.vg.mem (s.vg.gpr outReg) (s.vg.gpr lenReg).toNat, bvs inout.val⟩,
      ⟨List (BitVec 8), memoryBytes s'.vg.mem (s.vg.gpr .x0) (s.vg.gpr .x2).toNat,
        memoryBytes s'.vg.mem (s.vg.gpr outReg) (s.vg.gpr lenReg).toNat, bvs r.2.val⟩,
      ⟨List (BitVec 8), memoryBytes s'.vg.mem (s.vg.gpr .x5) 16, memoryBytes s'.vg.mem (s.vg.gpr dataReg) 16,
        bvs r.1.val⟩]
    premises := []
    pub := [⟨_, s.vg.gpr outReg⟩, ⟨_, s.vg.gpr inReg⟩, ⟨_, s.vg.gpr lenReg⟩, ⟨_, s.vg.gpr aadReg⟩,
      ⟨_, s.vg.gpr aadLenReg⟩, ⟨_, s.vg.gpr dataReg⟩, ⟨_, s.vg.sp⟩, ⟨_, s.vg.syms constsName⟩] }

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
  "Rind.Aarch64.ChaCha20Poly1305Sail" "rejected"
  "rind::low::aarch64::chacha20poly1305::chacha20_poly1305_seal"
  looseFrame testSealCall inout
  (testBinding .x0 .x1 .x2 .x3 .x4 .x5 32 36)

#assembly_axiom "../.tmp/prove/assembly-axioms/missing-byte-registration.lean"
  "Rind.Aarch64.ChaCha20Poly1305Sail" "rejected"
  "rind::low::aarch64::chacha20poly1305::unregistered"
  rind.aarch64.chacha20poly1305asm.seal_sail testSealCall inout
  (testBinding .x0 .x1 .x2 .x3 .x4 .x5 32 36)

#assembly_axiom "../.tmp/prove/assembly-axioms/wrong-byte-program.lean"
  "Rind.Aarch64.CompareSail" "rejected"
  "rind::low::aarch64::bignum_eq::bignum_eq"
  rind.aarch64.compare.ct_compare_16_sail testSealCall inout
  (testBinding .x0 .x1 .x2 .x3 .x4 .x5 32 36)

#assembly_axiom "../.tmp/prove/assembly-axioms/wrong-output.lean"
  "Rind.Aarch64.ChaCha20Poly1305Sail" "rejected"
  "rind::low::aarch64::chacha20poly1305::chacha20_poly1305_seal"
  rind.aarch64.chacha20poly1305asm.seal_sail testSealCall nonce
  (testBinding .x0 .x1 .x2 .x3 .x4 .x5 32 36)

#assembly_axiom "../.tmp/prove/assembly-axioms/missing-witness.lean"
  "Rind.Aarch64.ChaCha20Poly1305Sail" "rejected"
  "rind::low::aarch64::chacha20poly1305::chacha20_poly1305_seal"
  missingWitness testSealCall inout
  (testBinding .x0 .x1 .x2 .x3 .x4 .x5 32 36)

#assembly_axiom "../.tmp/prove/assembly-axioms/unrelated-witness.lean"
  "Rind.Aarch64.ChaCha20Poly1305Sail" "rejected"
  "rind::low::aarch64::chacha20poly1305::chacha20_poly1305_seal"
  unrelatedWitness testSealCall inout
  (testBinding .x0 .x1 .x2 .x3 .x4 .x5 32 36)

#assembly_axiom "../.tmp/prove/assembly-axioms/unrelated-constant-time.lean"
  "Rind.Aarch64.ChaCha20Poly1305Sail" "rejected"
  "rind::low::aarch64::chacha20poly1305::chacha20_poly1305_seal"
  unrelatedConstantTime testSealCall inout
  (testBinding .x0 .x1 .x2 .x3 .x4 .x5 32 36)

#assembly_axiom "../.tmp/prove/assembly-axioms/vacuous-public.lean"
  "Rind.Aarch64.ChaCha20Poly1305Sail" "rejected"
  "rind::low::aarch64::chacha20poly1305::chacha20_poly1305_seal"
  vacuousPublic testSealCall inout
  (testBinding .x0 .x1 .x2 .x3 .x4 .x5 32 36)

#assembly_axiom "../.tmp/prove/assembly-axioms/nonscalar.lean"
  "Rind.Aarch64.ChaCha20Poly1305Sail" "rejected"
  "rind::low::aarch64::chacha20poly1305::chacha20_poly1305_seal"
  rind.aarch64.chacha20poly1305asm.seal_sail testSealCall _
  (testBinding .x0 .x1 .x2 .x3 .x4 .x5 32 36)

#assembly_axiom "../.tmp/prove/assembly-axioms/wrong-register.lean"
  "Rind.Aarch64.ChaCha20Poly1305Sail" "rejected"
  "rind::low::aarch64::chacha20poly1305::chacha20_poly1305_seal"
  rind.aarch64.chacha20poly1305asm.seal_sail testSealCall inout
  (testBinding .x1 .x0 .x2 .x3 .x4 .x5 32 36)

#assembly_axiom "../.tmp/prove/assembly-axioms/wrong-offset.lean"
  "Rind.Aarch64.ChaCha20Poly1305Sail" "rejected"
  "rind::low::aarch64::chacha20poly1305::chacha20_poly1305_seal"
  rind.aarch64.chacha20poly1305asm.seal_sail testSealCall inout
  (testBinding .x0 .x1 .x2 .x3 .x4 .x5 32 40)

-- A theorem about RindIsa's `Exec` cannot stand in for Arm's Sail model.
#assembly_axiom "../.tmp/prove/assembly-axioms/model-execution.lean"
  "Rind.Aarch64.ChaCha20Poly1305Sail" "rejected"
  "rind::low::aarch64::chacha20poly1305::chacha20_poly1305_seal"
  rind.aarch64.chacha20poly1305asm.seal_correct testSealCall inout
  (testBinding .x0 .x1 .x2 .x3 .x4 .x5 32 36)

theorem modelLeakage :
    (∀ s, Pre s → ∃ t s', SailRun sealProg s t s' ∧ SealPost s s') ∧
      ConstantTime Rind.AArch64.isa Pre Pub sealProg ∧ ∃ s, Pre s :=
  ⟨seal_sail.1, seal_correct.2⟩

-- Neither can a leakage claim over `Exec`'s traces.
#assembly_axiom "../.tmp/prove/assembly-axioms/model-leakage.lean"
  "Rind.Aarch64.ChaCha20Poly1305Sail" "rejected"
  "rind::low::aarch64::chacha20poly1305::chacha20_poly1305_seal"
  modelLeakage testSealCall inout
  (testBinding .x0 .x1 .x2 .x3 .x4 .x5 32 36)

-- The closed linkage table must itself reject a swapped ABI register, even
-- before the proof generator checks the wrapper against its source theorem.
def wrongLinkage := assembly_call% "rind::low::aarch64::chacha20poly1305::chacha20_poly1305_seal"
  testSealCall inout
  (testBinding .x1 .x0 .x2 .x3 .x4 .x5 32 36)
