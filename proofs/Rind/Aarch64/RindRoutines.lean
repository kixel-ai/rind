module
public import Rind.Aarch64.RindSail
public import RindIsa.Proven
public import Rind.Aarch64.MlDsaCt
public import Rind.Aarch64.Sha256ScalarAsm
public import Rind.Aarch64.VpaesSail
public import Rind.Aarch64.VpaesModes
public import Rind.Aarch64.VpaesSetKey
import all ArmPilot.Scope

/-!
# Proven AArch64 routines in Sail

Every inline block and every call-free function in rind's AArch64 registry
except the single-block decryptors and inverse schedules use only instructions
refined against Sail. Those six await AESD or AESIMC. A placement certificate (`Layout`) for its image then
lifts each model run to Sail (`proven_returned`, `provenBlocks_lifted`), and
`.constant` lifts any model constant-time theorem about it to identical Sail
fetches and data addresses. Functions continue through the RET they end in.
`sha256Scalar` and `mlDsaPointwise` show the composition. Checked model
x30-preservation is now available for key setup, the schedule core, the shared CTR/CBC mode
callers, and the zero-count CTR/CBC path, while their linked Sail lifts still
need layout and per-stream runs.

Still open: the VPAES functions that call helpers need per-stream runs.
-/

@[expose] public section
namespace ArmPilot.Routine
open VG Rind.AArch64

/-- AESD and AESIMC still need Sail word refinements. -/
def pendingInverse : List String :=
  ["rind::low::aarch64::aes::aes128_block_dec_asm",
   "rind::low::aarch64::aes::aes192_block_dec_asm",
   "rind::low::aarch64::aes::aes256_block_dec_asm",
   "rind::low::aarch64::aes::aes128_invert_asm",
   "rind::low::aarch64::aes::aes192_invert_asm",
   "rind::low::aarch64::aes::aes256_invert_asm"]

/-- Pin the exact gap so either new unsupported code or a newly covered
inverse routine requires updating the lift. -/
theorem proven_supported :
    (proven.filter fun x => callFree x.prog && !supportedCode x.prog).map (·.path) = pendingInverse := by
  decide +kernel

/-- Only VPAES's callers use calls. -/
example : (proven.filter (!callFree ·.prog)).map (·.path) =
    ["rind::low::aarch64::vpaes_armv8::vpaes_set_encrypt_key",
     "rind::low::aarch64::vpaes_armv8::vpaes_set_decrypt_key",
     "rind::low::aarch64::vpaes_armv8::vpaes_schedule_core",
     "rind::low::aarch64::vpaes_armv8::vpaes_ctr32_encrypt_blocks",
     "rind::low::aarch64::vpaes_armv8::vpaes_cbc_encrypt",
     "rind::low::aarch64::vpaes_armv8::vpaes_encrypt",
     "rind::low::aarch64::vpaes_armv8::vpaes_decrypt"] := by
  decide +kernel

/-- Every registered block is call-free. -/
theorem provenBlocks_callFree : provenBlocks.all (callFree ·.2) := by decide +kernel

/-- Every registered block uses only instructions refined against Sail. -/
theorem provenBlocks_supported : provenBlocks.all (supportedCode ·.2) := by
  decide +kernel

variable {im : Image} {p r : Addr}

/-- The RET a lifted function ends in. -/
abbrev Ret (im : Image) (r : Addr) : Prop := im.fetch r = some (.ofNat 32 AArch64.retWord)

theorem proven_returned {Pre : State → Prop} {x : Proven} (hx : x ∈ proven) (flat : callFree x.prog)
    (ready : x.path ∉ pendingInverse) (layout : Layout im x.prog p r) (preserve : PreservesX30 x.prog Pre)
    (ret : Ret im r) :
    Returned im x.prog p Pre := by
  have ok : supportedCode x.prog := by
    by_contra h
    apply ready
    rw [← proven_supported]
    exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, by simp [flat, h]⟩, rfl⟩
  exact (layout.lifted ok flat).returned preserve ret

theorem provenBlocks_lifted {x : String × Prog isa} (hx : x ∈ provenBlocks)
    (layout : Layout im x.2 p r) : Lifted im x.2 p r :=
  layout.lifted (List.all_eq_true.mp provenBlocks_supported x hx)
    (List.all_eq_true.mp provenBlocks_callFree x hx)

private theorem sha256Scalar_preservesX30 :
    PreservesX30 Sha256Scalar.prog rind.aarch64.sha256Scalar.Pre := by
    intro s t u pre run
    obtain ⟨v, correct, post⟩ := rind.aarch64.sha256Scalar.correct s pre
    rw [(run.det correct).2]
    exact post.abi.1 .x30 (by decide)

theorem sha256Scalar_returned (layout : Layout im Sha256Scalar.prog p r) (ret : Ret im r) :
    Returned im Sha256Scalar.prog p rind.aarch64.sha256Scalar.Pre :=
  (layout.lifted (by decide +kernel) (by decide +kernel)).returned sha256Scalar_preservesX30 ret

theorem sha256Scalar (layout : Layout im Sha256Scalar.prog p r) (ret : Ret im r) :
    ReturnedConstant im Sha256Scalar.prog p rind.aarch64.sha256Scalar.Pre rind.aarch64.sha256hw.Pub :=
  (sha256Scalar_returned layout ret).constant rind.aarch64.sha256Scalar.constant_time

theorem mlDsaPointwise (n : Nat) (h : n = 4 ∨ n = 5 ∨ n = 7) (layout : Layout im (MlDsa.pointwiseAcc n) p r) :
    LiftedConstant im (MlDsa.pointwiseAcc n) p r (fun _ => True) rind.aarch64.MlDsaCt.PointwisePublic := by
  rcases h with rfl | rfl | rfl
  · exact (layout.lifted (by decide +kernel) (by decide +kernel)).constant
      rind.aarch64.MlDsaCt.pointwise_acc_l4_ct
  · exact (layout.lifted (by decide +kernel) (by decide +kernel)).constant
      rind.aarch64.MlDsaCt.pointwise_acc_l5_ct
  · exact (layout.lifted (by decide +kernel) (by decide +kernel)).constant
      rind.aarch64.MlDsaCt.pointwise_acc_l7_ct

/-! The one-block VPAES wrappers now expose the checked model link-register
preservation consumed by their linked Sail execution theorem. -/
theorem vpaesBlockPreservesX30 (dec : Bool) (alg : rind.vale.Algorithm)
    (ks : List rind.vale.Quad32) :
    PreservesX30 (rind.aarch64.vpaes.blockCode dec)
      (fun s => rind.aarch64.vpaes.BlockPre dec alg ks s) :=
  rind.aarch64.vpaes.block_preserves_x30 dec alg ks

/-! The key setup and multi-block callers have checked model runs whose ABI
preservation supplies the link-register premise for their later Sail lifts. -/
theorem vpaesSetKeyPreservesX30 (dec : Bool) (alg : rind.vale.Algorithm)
    (kw : rind.aarch64.vpaes.Words) :
    PreservesX30 (Rind.AArch64.Vpaes.setKey dec)
      (fun s => rind.aarch64.vpaes.KeyPre alg kw s) := by
  intro s t b pre run
  obtain ⟨t', v, canonical, post⟩ := rind.aarch64.vpaes.setKey_run dec pre
  have same : t' = t := (run.det canonical).1.symm
  rw [same] at canonical
  obtain ⟨_, rfl⟩ := Exec.det canonical run
  exact post.abi.1 .x30 (by decide)

def VpaesSchedulePre (s : rind.aarch64.asm.S) : Prop :=
  ∃ k, ∃ _ : rind.aarch64.vpaes.Initial k, ∃ _ : rind.aarch64.vpaes.Buffers k,
    ∃ _ : rind.aarch64.vpaes.SavedFrame k,
      k.start = rind.aarch64.vpaes.pushFrame s ∧
      s.vg.sp.toNat % 16 = 0 ∧
      InRegions s.vg.wr (rind.aarch64.vpaes.frame s) 16

set_option maxHeartbeats 1200000 in
theorem vpaesScheduleCorePreservesX30 :
    PreservesX30 Rind.AArch64.Vpaes.scheduleCore
      VpaesSchedulePre := by
  intro s t b pre run
  obtain ⟨k, i, buffers, saved, start, aligned, writable⟩ := pre
  obtain ⟨t', u, canonical, done⟩ := rind.aarch64.vpaes.schedule_correct start aligned writable i buffers saved
  have same : t' = t := (run.det canonical).1.symm
  rw [same] at canonical
  obtain ⟨_, rfl⟩ := Exec.det canonical run
  have saved_link : k.start.vg.mem.read (k.start.vg.sp + 8) 8 = s.vg.gpr .x30 := by
    rw [start, rind.aarch64.vpaes.pushFrame]
    exact (rind.aarch64.vpaes.getFrame s).2
  exact done.lr.trans saved_link

/-! Expose the complete schedule-core model witness alongside its checked
link-register theorem.  A later Sail lift can consume this contract directly
once its emitted layout certificate is available. -/
theorem vpaesScheduleCoreRun (pre : VpaesSchedulePre s) :
    ∃ t v, Exec Rind.AArch64.isa Rind.AArch64.Vpaes.scheduleCore s t v ∧
      ∃ k, ∃ _ : rind.aarch64.vpaes.Initial k, ∃ _ : rind.aarch64.vpaes.Buffers k,
        ∃ _ : rind.aarch64.vpaes.SavedFrame k,
          k.start = rind.aarch64.vpaes.pushFrame s ∧ rind.aarch64.vpaes.Done k v := by
  obtain ⟨k, initial, buffers, saved, start, aligned, writable⟩ := pre
  obtain ⟨t, v, run, done⟩ := rind.aarch64.vpaes.schedule_correct start aligned writable
    initial buffers saved
  exact ⟨t, v, run, k, initial, buffers, saved, start, done⟩

theorem vpaesEmptyPreservesX30 (m : rind.aarch64.vpaes.Mode) :
    PreservesX30 (rind.aarch64.vpaes.modeCode m)
      (rind.aarch64.vpaes.EmptyPre m) := by
  intro s t b pre run
  obtain ⟨u, canonical, abi, _, _⟩ := rind.aarch64.vpaes.empty_run m pre
  have same : rind.aarch64.vpaes.emptyTrace m s.vg.sp = t := (run.det canonical).1.symm
  rw [same] at canonical
  obtain ⟨_, rfl⟩ := Exec.det canonical run
  exact abi.1 .x30 (by decide)

theorem vpaesModePreservesX30 (m : rind.aarch64.vpaes.Mode) :
    PreservesX30 (rind.aarch64.vpaes.modeCode m)
      (fun s => ∃ j, j.start = s ∧ j.mode = m ∧ rind.aarch64.vpaes.ModePre j) := by
  intro s t b pre run
  obtain ⟨j, rfl, mode, pre⟩ := pre
  subst m
  obtain ⟨v, canonical, post⟩ := pre.run
  have same : j.trace = t := (run.det canonical).1.symm
  rw [same] at canonical
  obtain ⟨_, rfl⟩ := Exec.det canonical run
  exact post.abi.1 .x30 (by decide)

end ArmPilot.Routine

/-! Keep the axiom boundary explicit for the VPAES block lift. -/
/-- info: 'ArmPilot.Routine.vpaesBlockPreservesX30' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArmPilot.Routine.vpaesBlockPreservesX30

/-- info: 'ArmPilot.Routine.vpaesSetKeyPreservesX30' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArmPilot.Routine.vpaesSetKeyPreservesX30

/-- info: 'ArmPilot.Routine.vpaesScheduleCorePreservesX30' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArmPilot.Routine.vpaesScheduleCorePreservesX30

/-- info: 'ArmPilot.Routine.vpaesScheduleCoreRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArmPilot.Routine.vpaesScheduleCoreRun

/-- info: 'ArmPilot.Routine.vpaesEmptyPreservesX30' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArmPilot.Routine.vpaesEmptyPreservesX30

/-- info: 'ArmPilot.Routine.vpaesModePreservesX30' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArmPilot.Routine.vpaesModePreservesX30
