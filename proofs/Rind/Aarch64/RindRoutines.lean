module
public import Rind.Aarch64.RindSail
public import RindIsa.Proven
public import Rind.Aarch64.MlDsaCt
public import Rind.Aarch64.Sha256ScalarAsm
public import Rind.Aarch64.VpaesSail
public import Rind.Aarch64.VpaesPlacement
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
`sha256Scalar` and `mlDsaPointwise` show the composition. VPAES key setup and the schedule core have
fixed-trace runs for every input stream. Their emitted functions lift through RET
under linker assumptions. One-block wrappers still require placement, and
CTR/CBC has model x30 preservation but still needs per-stream runs.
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

section ScheduleCore
open Rind.AArch64.Vpaes rind.aarch64.vpaes rind.aarch64.taint

/-- The caller fixes the setup, including the frame saved on entry, before
the linker supplies any helper-call inputs. -/
structure ScheduleEntry (s : State) (k : Setup) : Prop where
  initial : Initial k
  buffers : Buffers k
  saved : SavedFrame k
  start : k.start = pushFrame s
  aligned : s.vg.sp.toNat % 16 = 0
  writable : InRegions s.vg.wr (rind.aarch64.vpaes.frame s) 16

def VpaesSchedulePre (s : State) : Prop := ∃ k, ScheduleEntry s k

variable {s : State} {k : Setup}

/-- The model run and its original setup. -/
theorem vpaesScheduleCoreRun (pre : VpaesSchedulePre s) :
    ∃ t v, Exec isa scheduleCore s t v ∧ ∃ k, ScheduleEntry s k ∧ Done k v := by
  obtain ⟨k, h⟩ := pre
  obtain ⟨t, v, run, done⟩ := schedule_correct h.start h.aligned h.writable h.initial h.buffers h.saved
  exact ⟨t, v, run, k, h, done⟩

theorem vpaesScheduleCorePreservesX30 : PreservesX30 scheduleCore VpaesSchedulePre := by
  intro s t b pre run
  obtain ⟨_, _, canonical, _, h, done⟩ := vpaesScheduleCoreRun pre
  rw [(run.det canonical).2, done.lr, h.start]
  exact (getFrame s).2

/-- x0–x3 and x8 carry the input address, length, destination, direction and row offset. -/
def SchedulePublic := Agree [consts] ⟨0x10f, false⟩

theorem vpaesScheduleCoreConstantTime :
    ConstantTime isa (fun _ => True) SchedulePublic scheduleCore := by
  apply constantTime_of_check (a' := ⟨0xd0f, false⟩)
  decide +kernel

/-- A helper's linker inputs cannot change the initial memory or any scheduled store. -/
private theorem through_feed (k : Setup) (u : Inputs) (i : Nat) :
    ({ k with start := feed k.start u } : Setup).through i = k.through i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Setup.through, ih]; rfl

/-- The same trace and the same schedule specification work for every stream. -/
theorem vpaesScheduleCoreInputs (h : ScheduleEntry s k)
    {t b} (run : Exec isa scheduleCore s t b) (u : Inputs) :
    ∃ v, Exec isa scheduleCore (feed s u) t v ∧ v.vg.gpr .x30 = s.vg.gpr .x30 ∧ Done k v := by
  let ku := { k with start := feed k.start u }
  have start : ku.start = pushFrame (feed s u) := congrArg (feed · u) h.start
  have i := h.initial
  have buf := h.buffers
  have initial : Initial ku := ⟨i.dir, i.dest, i.offset, i.bits, i.read, i.data, i.short, i.long⟩
  have buffers : Buffers ku :=
    ⟨⟨buf.constants.readable, buf.constants.row⟩, buf.aligned, buf.tablesSafe, buf.write⟩
  have saved : SavedFrame ku := ⟨h.saved.aligned, h.saved.read, h.saved.safe⟩
  obtain ⟨t', v, e, post⟩ := schedule_correct start h.aligned h.writable initial buffers saved
  have pub : SchedulePublic s (feed s u) :=
    ⟨fun _ _ => rfl, by simp, rfl, fun _ _ => rfl⟩
  have trace := vpaesScheduleCoreConstantTime _ _ _ _ _ _ trivial trivial pub run e
  have done : Done k v := ⟨post.gpr, post.v, post.sp, post.fp, post.lr, post.rd, post.wr,
    post.mem.trans (through_feed k u _), post.zero⟩
  refine ⟨v, trace.symm ▸ e, ?_, done⟩
  rw [done.lr, h.start]
  exact (getFrame s).2

/-- A single trace length bounds all choices of the helper-call inputs. -/
theorem vpaesScheduleCoreTotal (pre : VpaesSchedulePre s) : ∃ n, Total scheduleCore s n := by
  obtain ⟨t, _, run, _, h, _⟩ := vpaesScheduleCoreRun pre
  refine ⟨t.length, fun u => ?_⟩
  obtain ⟨v, e, _⟩ := vpaesScheduleCoreInputs h run u
  exact ⟨t, v, e, Nat.le_refl _⟩

/-- Two fixed-trace input contracts share one decoder through the outer RET. -/
private theorem paired {code : Prog isa} {a b : Machine} {s' : State} {t : List Leak}
    (layout : Layout im code a.pc r) (ok : supportedCode code) (ret : Ret im r)
    (pc : b.pc = a.pc) (rel : RindRelated s a) (rel' : RindRelated s' b)
    (sym : s.vg.syms = im.symbols) (sym' : s'.vg.syms = im.symbols)
    (P Q : State → Prop)
    (left : ∀ u, ∃ v, Exec isa code (feed s u) t v ∧ v.vg.gpr .x30 = s.vg.gpr .x30 ∧ P v)
    (right : ∀ u, ∃ w, Exec isa code (feed s' u) t w ∧ w.vg.gpr .x30 = s'.vg.gpr .x30 ∧ Q w) :
    ∃ pcs data x y v w, SailExec im a pcs x ∧ SailExec im b pcs y ∧
      RindRelated v x ∧ RindRelated w y ∧ P v ∧ Q w ∧
      x.pc = a.x 30 ∧ y.pc = b.x 30 ∧ x.trace = a.trace ++ data ∧ y.trace = b.trace ++ data := by
  obtain ⟨_, unique, go⟩ := (layout.lifts ok).routine ret
  obtain ⟨_, _, _, _, path, rv, lr, post, obs, log⟩ := go t P rel sym rfl left
  obtain ⟨_, _, _, _, path', relW, lr', post', obs', log'⟩ := go t Q rel' sym' pc right
  obtain ⟨rfl, rfl, _⟩ := unique obs obs' (a := []) (b := []) rfl
  exact ⟨_, _, _, _, _, _, path, path', rv, relW, post, post', lr, lr', log, log'⟩

/-- Public-equivalent calls to the loaded core return to their own links
with their own schedules and identical observations. -/
theorem vpaesScheduleCoreSail {a b : Machine} {s' : State} {k' : Setup}
    (core : Loaded im scheduleCore a.pc) (helpers : ScheduleHelpers im) (pc : b.pc = a.pc)
    (h : ScheduleEntry s k) (h' : ScheduleEntry s' k') (pub : SchedulePublic s s')
    (rel : RindRelated s a) (rel' : RindRelated s' b)
    (sym : s.vg.syms = im.symbols) (sym' : s'.vg.syms = im.symbols) :
    ∃ pcs data x y v w, SailExec im a pcs x ∧ SailExec im b pcs y ∧
      RindRelated v x ∧ RindRelated w y ∧ Done k v ∧ Done k' w ∧
      x.pc = a.x 30 ∧ y.pc = b.x 30 ∧ x.trace = a.trace ++ data ∧ y.trace = b.trace ++ data := by
  obtain ⟨t, _, run, _⟩ := vpaesScheduleCoreRun ⟨k, h⟩
  obtain ⟨t', _, run', _⟩ := vpaesScheduleCoreRun ⟨k', h'⟩
  obtain rfl := vpaesScheduleCoreConstantTime _ _ _ _ _ _ trivial trivial pub run run'
  obtain ⟨_, layout, ret⟩ := scheduleCoreLayout core helpers
  exact paired layout (by decide +kernel) ret pc rel rel' sym sym' (Done k) (Done k')
    (vpaesScheduleCoreInputs h run) (vpaesScheduleCoreInputs h' run')

end ScheduleCore

namespace rind.aarch64.vpaes

theorem KeyPre.feed (pre : rind.aarch64.vpaes.KeyPre alg kw s) (u : Inputs) :
    rind.aarch64.vpaes.KeyPre alg kw (feed s u) := by
  exact ⟨⟨pre.constants.readable, pre.constants.row⟩, pre.aligned, pre.stack, pre.writable,
    pre.bits, pre.read, pre.data, pre.write, pre.inputSafe, pre.inputKey, pre.tablesSafe,
    pre.tablesKey, pre.keySafe⟩

end rind.aarch64.vpaes

theorem vpaesSetKeyInputs (dec : Bool) (alg : rind.vale.Algorithm)
    (kw : rind.aarch64.vpaes.Words) (pre : rind.aarch64.vpaes.KeyPre alg kw s)
    {t b} (run : Exec Rind.AArch64.isa (Rind.AArch64.Vpaes.setKey dec) s t b) (u : Inputs) :
    ∃ v, Exec Rind.AArch64.isa (Rind.AArch64.Vpaes.setKey dec) (feed s u) t v ∧
      v.vg.gpr .x30 = s.vg.gpr .x30 ∧ rind.aarch64.vpaes.KeyPost dec alg kw s v := by
  obtain ⟨t', v, e, post⟩ := rind.aarch64.vpaes.setKey_run dec (rind.aarch64.vpaes.KeyPre.feed pre u)
  have pub : rind.aarch64.taint.Agree [Rind.AArch64.Vpaes.consts] ⟨7, false⟩ s (feed s u) := by
    refine ⟨fun _ _ => rfl, ?_, rfl, ?_⟩
    · intro _
      exact ⟨rfl, rfl, rfl, rfl⟩
    · intro _ _
      rfl
  have trace : t = t' := rind.aarch64.vpaes.setKey_constant_time dec s (feed s u) t t' b v
    trivial trivial pub run e
  rw [← trace] at e
  have post' : rind.aarch64.vpaes.KeyPost dec alg kw s v := by
    refine ⟨?_, ?_, ?_, post.zero, ?_, post.fp⟩
    · simpa [rind.aarch64.vpaes.baseKey, feed] using post.rounds
    · intro i hi
      simpa [rind.aarch64.vpaes.baseKey, feed] using post.key i hi
    · intro i hs hk
      apply post.other i
      · simpa [rind.aarch64.vpaes.stackKey, feed] using hs
      · simpa [rind.aarch64.vpaes.baseKey, feed] using hk
    · refine ⟨?_, ?_, ?_⟩
      · intro r hr
        simpa [feed] using post.abi.1 r hr
      · simpa [feed] using post.abi.2.1
      · simpa [feed] using post.abi.2.2
  exact ⟨v, e, post'.abi.1 .x30 (by decide), post'⟩

theorem vpaesSetKeyTotal (dec : Bool) (alg : rind.vale.Algorithm)
    (kw : rind.aarch64.vpaes.Words) (pre : rind.aarch64.vpaes.KeyPre alg kw s) :
    ∃ n, Total (Rind.AArch64.Vpaes.setKey dec) s n := by
  obtain ⟨t, b, run, _⟩ := rind.aarch64.vpaes.setKey_run dec pre
  refine ⟨t.length, ?_⟩
  intro u
  obtain ⟨v, e, _, _⟩ := vpaesSetKeyInputs dec alg kw pre run u
  exact ⟨t, v, e, Nat.le_refl _⟩

open Rind.AArch64.Vpaes _root_.rind.aarch64.vpaes rind.aarch64.taint in
/-- Both key setup directions return their own key schedules and have
identical Sail observations for public-equivalent inputs. -/
theorem vpaesSetKeySail {a b : Machine} {s s' : State} {alg : rind.vale.Algorithm}
    {kw kw' : Words} (dec : Bool) (caller : Loaded im (setKey dec) a.pc)
    (core : Loaded im scheduleCore (helperPc im "schedule_core")) (helpers : ScheduleHelpers im)
    (pc : b.pc = a.pc) (pre : KeyPre alg kw s) (pre' : KeyPre alg kw' s')
    (pub : Agree [consts] ⟨7, false⟩ s s')
    (rel : RindRelated s a) (rel' : RindRelated s' b)
    (sym : s.vg.syms = im.symbols) (sym' : s'.vg.syms = im.symbols) :
    ∃ pcs data x y v w, SailExec im a pcs x ∧ SailExec im b pcs y ∧
      RindRelated v x ∧ RindRelated w y ∧ KeyPost dec alg kw s v ∧ KeyPost dec alg kw' s' w ∧
      x.pc = a.x 30 ∧ y.pc = b.x 30 ∧ x.trace = a.trace ++ data ∧ y.trace = b.trace ++ data := by
  obtain ⟨_, _, run, _⟩ := setKey_run dec pre
  obtain ⟨_, _, run', _⟩ := setKey_run dec pre'
  obtain rfl := setKey_constant_time dec _ _ _ _ _ _ trivial trivial pub run run'
  obtain ⟨_, layout, ret⟩ := setKeyLayout dec caller core helpers
  exact paired layout (by cases dec <;> decide +kernel) ret pc rel rel' sym sym'
    (KeyPost dec alg kw s) (KeyPost dec alg kw' s')
    (vpaesSetKeyInputs dec alg kw pre run) (vpaesSetKeyInputs dec alg kw' pre' run')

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

/-! These model proofs use only Lean's logical axioms. The linked Sail
proofs also use ArmPilot's bit-vector certificates. -/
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

/-- info: 'ArmPilot.Routine.vpaesScheduleCoreConstantTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArmPilot.Routine.vpaesScheduleCoreConstantTime

/-- info: 'ArmPilot.Routine.vpaesScheduleCoreInputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArmPilot.Routine.vpaesScheduleCoreInputs

/-- info: 'ArmPilot.Routine.vpaesScheduleCoreTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArmPilot.Routine.vpaesScheduleCoreTotal

/-- info: 'ArmPilot.Routine.vpaesSetKeyInputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArmPilot.Routine.vpaesSetKeyInputs

/-- info: 'ArmPilot.Routine.vpaesSetKeyTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArmPilot.Routine.vpaesSetKeyTotal

/-- info: 'ArmPilot.Routine.vpaesEmptyPreservesX30' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArmPilot.Routine.vpaesEmptyPreservesX30

/-- info: 'ArmPilot.Routine.vpaesModePreservesX30' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArmPilot.Routine.vpaesModePreservesX30
