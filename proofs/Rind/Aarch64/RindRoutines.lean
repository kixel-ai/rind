module
public import Rind.Aarch64.RindSail
public import Rind.Aarch64.SailRun
public import RindIsa.Proven
public import Rind.Aarch64.MlDsaCt
public import Rind.Aarch64.PointSelectAsm
public import Rind.Aarch64.Sha256ScalarSail
public import Rind.Aarch64.VpaesSail
public import Rind.Aarch64.VpaesPlacement
public import Rind.Aarch64.VpaesModes
public import Rind.Aarch64.VpaesSetKey
import all ArmPilot.Scope
meta import RindIsa.Proven
meta import Rind.Aarch64.RindPlacement
meta import Rind.Aarch64.RindSail

/-!
# Proven AArch64 routines in Sail

Every inline block and every call-free function in rind's AArch64 registry
except the Argon2 compressions, the single-block decryptors and the inverse
schedules use only instructions refined against Sail. The Argon2 pair awaits
UMULL and UMLAL, the other six AESD or AESIMC. A placement certificate (`Layout`) for its image then
lifts each model run to Sail (`proven_returned`, `provenBlocks_lifted`). The
emitted words of most call-free functions follow the generic layout that
`placed` checks, so their loaded words alone supply it (`proven_loaded`), and
`.constant` lifts any model constant-time theorem about it to identical Sail
fetches and data addresses. Functions continue through the RET they end in.
`sha256ScalarSail` derives placement from the loaded function; `mlDsaPointwise`
and `pointSelect` take a placement certificate. VPAES key setup, the schedule
core and both modes have fixed-trace runs for every input stream. Their emitted
functions lift through RET under linker assumptions, including empty calls.
One-block wrappers lift through RET under the same assumptions. When every
BL encodes its callee's address (`Loaded im.direct`), the `Direct` theorems
state these lifts for the machines' own word-by-word runs.
-/

@[expose] public section
namespace ArmPilot.Routine
open VG Rind.AArch64

/-- UMULL, UMLAL, AESD and AESIMC still need Sail word refinements. -/
def pending : List String :=
  ["rind::low::aarch64::argon2::neon",
   "rind::low::aarch64::argon2::sha3",
   "rind::low::aarch64::aes::aes128_block_dec_asm",
   "rind::low::aarch64::aes::aes192_block_dec_asm",
   "rind::low::aarch64::aes::aes256_block_dec_asm",
   "rind::low::aarch64::aes::aes128_invert_asm",
   "rind::low::aarch64::aes::aes192_invert_asm",
   "rind::low::aarch64::aes::aes256_invert_asm"]

/-- Pin the exact gap so either new unsupported code or a newly covered
pending routine requires updating the lift. -/
theorem proven_supported :
    (proven.filter fun x => callFree x.prog && !supportedCode x.prog).map (·.path) = pending := by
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
    (ready : x.path ∉ pending) (layout : Layout im x.prog p r) (preserve : PreservesX30 x.prog Pre)
    (ret : Ret im r) :
    Returned im x.prog p Pre := by
  have ok : supportedCode x.prog := by
    by_contra h
    apply ready
    rw [← proven_supported]
    exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, by simp [flat, h]⟩, rfl⟩
  exact (layout.lifted ok flat).returned preserve ret

-- Call-free functions outside the generic layout: the VPAES mangle pads to
-- an aligned entry, the VPAES cipher cores share a round entry, and
-- ChaCha20-Poly1305 shares loop entries. Compiled evaluation pins the list.
-- Each use of `placed` is a kernel check.
#guard (proven.filter fun x => callFree x.prog && !placed x.prog).map (·.path) ==
  ["rind::low::aarch64::vpaes_armv8::vpaes_schedule_mangle",
   "rind::low::aarch64::vpaes_armv8::vpaes_encrypt_core",
   "rind::low::aarch64::vpaes_armv8::vpaes_encrypt_2x",
   "rind::low::aarch64::vpaes_armv8::vpaes_decrypt_core",
   "rind::low::aarch64::vpaes_armv8::vpaes_decrypt_2x",
   "rind::low::aarch64::chacha20poly1305::chacha20_poly1305_seal",
   "rind::low::aarch64::chacha20poly1305::chacha20_poly1305_open"]

/-- A placed call-free function lifts through RET from its loaded words alone. -/
theorem proven_loaded {Pre : State → Prop} {x : Proven} (hx : x ∈ proven) (flat : callFree x.prog)
    (ready : x.path ∉ pending) (fits : placed x.prog) (load : LoadedCode im x.prog p)
    (preserve : PreservesX30 x.prog Pre) : Returned im x.prog p Pre := by
  obtain ⟨_, layout, ret⟩ := load.function fits
  exact proven_returned hx flat ready layout preserve ret

theorem provenBlocks_lifted {x : String × Prog isa} (hx : x ∈ provenBlocks)
    (layout : Layout im x.2 p r) : Lifted im x.2 p r :=
  layout.lifted (List.all_eq_true.mp provenBlocks_supported x hx)
    (List.all_eq_true.mp provenBlocks_callFree x hx)

theorem pointSelect_preservesX30 :
    PreservesX30 PointSelect.prog rind.aarch64.pointSelect.Pre := by
  intro s t u pre run
  obtain ⟨_, v, correct, post⟩ := rind.aarch64.pointSelect.correct s pre
  rw [(run.det correct).2]
  exact post.frame.gpr .x30 (by decide)

theorem pointSelect_returned (layout : Layout im PointSelect.prog p r) (ret : Ret im r) :
    Returned im PointSelect.prog p rind.aarch64.pointSelect.Pre :=
  (layout.lifted (by decide +kernel) (by decide +kernel)).returned pointSelect_preservesX30 ret

theorem pointSelect (layout : Layout im PointSelect.prog p r) (ret : Ret im r) :
    ReturnedConstant im PointSelect.prog p rind.aarch64.pointSelect.Pre rind.aarch64.pointSelect.Pub :=
  (pointSelect_returned layout ret).constant fun s₁ s₂ _ _ _ _ _ _ pub e₁ e₂ =>
    rind.aarch64.pointSelect.constant_time s₁ s₂ _ _ _ _ trivial trivial pub e₁ e₂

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

/-- Public-equivalent calls to the loaded core return to their own links
with their own schedules and identical observations. -/
theorem vpaesScheduleCoreSail {a b : Machine} {s' : State} {k' : Setup}
    (core : Loaded im scheduleCore a.pc) (helpers : ScheduleHelpers im) (pc : b.pc = a.pc)
    (h : ScheduleEntry s k) (h' : ScheduleEntry s' k') (pub : SchedulePublic s s')
    (rel : RindRelated s a) (rel' : RindRelated s' b)
    (sym : s.vg.syms = im.symbols) (sym' : s'.vg.syms = im.symbols) :
    Paired (SailExec im) a b (Done k) (Done k') := by
  obtain ⟨t, _, run, _⟩ := vpaesScheduleCoreRun ⟨k, h⟩
  obtain ⟨t', _, run', _⟩ := vpaesScheduleCoreRun ⟨k', h'⟩
  obtain rfl := vpaesScheduleCoreConstantTime _ _ _ _ _ _ trivial trivial pub run run'
  obtain ⟨_, layout, ret⟩ := scheduleCoreLayout core helpers
  exact ((layout.lifts (by decide +kernel)).routine ret).paired pc rel rel' sym sym' (Done k) (Done k')
    (vpaesScheduleCoreInputs h run) (vpaesScheduleCoreInputs h' run')

/-- When each BL encodes its callee's address, the paired calls are the
machines' own word-by-word runs. -/
theorem vpaesScheduleCoreDirect {a b : Machine} {s' : State} {k' : Setup}
    (core : Loaded im.direct scheduleCore a.pc) (helpers : ScheduleHelpers im.direct)
    (pc : b.pc = a.pc) (h : ScheduleEntry s k) (h' : ScheduleEntry s' k')
    (pub : SchedulePublic s s') (rel : RindRelated s a) (rel' : RindRelated s' b)
    (sym : s.vg.syms = im.symbols) (sym' : s'.vg.syms = im.symbols) :
    Paired im.Runs a b (Done k) (Done k') :=
  (vpaesScheduleCoreSail core helpers pc h h' pub rel rel' sym sym').direct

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
    Paired (SailExec im) a b (KeyPost dec alg kw s) (KeyPost dec alg kw' s') := by
  obtain ⟨_, _, run, _⟩ := setKey_run dec pre
  obtain ⟨_, _, run', _⟩ := setKey_run dec pre'
  obtain rfl := setKey_constant_time dec _ _ _ _ _ _ trivial trivial pub run run'
  obtain ⟨_, layout, ret⟩ := setKeyLayout dec caller core helpers
  exact ((layout.lifts (by cases dec <;> decide +kernel)).routine ret).paired pc rel rel' sym sym'
    (KeyPost dec alg kw s) (KeyPost dec alg kw' s')
    (vpaesSetKeyInputs dec alg kw pre run) (vpaesSetKeyInputs dec alg kw' pre' run')

open Rind.AArch64.Vpaes _root_.rind.aarch64.vpaes rind.aarch64.taint in
/-- When each BL encodes its callee's address, the paired calls are the
machines' own word-by-word runs. -/
theorem vpaesSetKeyDirect {a b : Machine} {s s' : State} {alg : rind.vale.Algorithm}
    {kw kw' : Words} (dec : Bool) (caller : Loaded im.direct (setKey dec) a.pc)
    (core : Loaded im.direct scheduleCore (helperPc im "schedule_core"))
    (helpers : ScheduleHelpers im.direct)
    (pc : b.pc = a.pc) (pre : KeyPre alg kw s) (pre' : KeyPre alg kw' s')
    (pub : Agree [consts] ⟨7, false⟩ s s')
    (rel : RindRelated s a) (rel' : RindRelated s' b)
    (sym : s.vg.syms = im.symbols) (sym' : s'.vg.syms = im.symbols) :
    Paired im.Runs a b (KeyPost dec alg kw s) (KeyPost dec alg kw' s') :=
  (vpaesSetKeySail dec caller core helpers pc pre pre' pub rel rel' sym sym').direct

theorem vpaesEmptyPreservesX30 (m : rind.aarch64.vpaes.Mode) :
    PreservesX30 (rind.aarch64.vpaes.modeCode m)
      (rind.aarch64.vpaes.EmptyPre m) := by
  intro s t b pre run
  obtain ⟨u, canonical, abi, _, _⟩ := rind.aarch64.vpaes.empty_run m pre
  have same : rind.aarch64.vpaes.emptyTrace m s.vg.sp = t := (run.det canonical).1.symm
  rw [same] at canonical
  obtain ⟨_, rfl⟩ := Exec.det canonical run
  exact abi.1 .x30 (by decide)

section Modes
open _root_.rind.aarch64.vpaes

variable {j : Job} {m : Mode} {s : State}

/-- Replacing the unused inputs leaves every CBC chaining value unchanged. -/
private theorem chain_feed (j : Job) (u : Inputs) (i : Nat) :
    ({ j with start := feed j.start u } : Job).chain i = j.chain i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Job.chain, Job.chain, ih]; rfl

/-- The public layout fixes the trace. Each stream still computes the output
and final IV of the original job. -/
theorem vpaesModeInputs (h : ModePre j) (u : Inputs) :
    ∃ v, Exec isa (modeCode j.mode) (feed j.start u) j.trace v ∧
      v.vg.gpr .x30 = j.start.vg.gpr .x30 ∧ ModePost j v := by
  let k := { j with start := feed j.start u }
  have pre : ModePre k :=
    ⟨⟨h.bound, h.write, h.safeKey, h.safeTable, h.aligned, h.table, h.row, h.key, h.rounds, h.word⟩,
      h.pos, h.src, h.dst, h.len, h.schedule, h.iv, h.dir, h.syms, h.sp, h.stack, h.writable,
      h.read, h.update, h.ivSafe, h.ivKey, h.ivTable, h.dataStack, h.ivStack, h.keyStack, h.tableStack⟩
  obtain ⟨v, e, post⟩ := pre.run
  refine ⟨v, e, post.abi.1 .x30 (by decide), ?_, ?_, post.mem, post.abi, post.fp⟩
  · intro i hi
    have eq : k.out i = j.out i := by rw [Job.out, Job.out, chain_feed]; rfl
    exact (post.result i hi).trans eq
  · exact post.iv.trans (by rw [chain_feed]; rfl)

theorem vpaesModeTotal (h : ModePre j) : Total (modeCode j.mode) j.start j.trace.length := by
  intro u
  obtain ⟨v, e, _⟩ := vpaesModeInputs h u
  exact ⟨_, v, e, Nat.le_refl _⟩

/-- CBC touches no memory on empty input. CTR may write its save area. -/
def EmptyPost (m : Mode) (s v : State) : Prop :=
  AArch64.abiPreserved s.vg v.vg ∧ v.x29 = s.x29 ∧
    ∀ x, (m = .ctr → ¬(x - bottom .ctr s).toNat < 80) → v.vg.mem x = s.vg.mem x

theorem vpaesEmptyInputs (pre : EmptyPre m s) (u : Inputs) :
    ∃ v, Exec isa (modeCode m) (feed s u) (emptyTrace m s.vg.sp) v ∧
      v.vg.gpr .x30 = s.vg.gpr .x30 ∧ EmptyPost m s v := by
  obtain ⟨v, e, abi, fp, mem⟩ := empty_run m (s := feed s u) ⟨pre.1, pre.2⟩
  exact ⟨v, e, abi.1 .x30 (by decide), abi, fp, mem⟩

theorem vpaesEmptyTotal (h : EmptyPre m s) : Total (modeCode m) s (emptyTrace m s.vg.sp).length := by
  intro u
  obtain ⟨v, e, _⟩ := vpaesEmptyInputs h u
  exact ⟨_, v, e, Nat.le_refl _⟩

/-- The caller supplies the loaded helper images reached by the selected mode.
CBC's pair loop also uses the alignment of its function entry. -/
def ModeHelpers (im : Image) (m : Mode) (p : Addr) : Prop :=
  if m = .ctr then CtrHelpers im else CbcHelpers im ∧ ∃ n : Nat, p = BitVec.ofNat 64 (16*n)

private theorem modeThroughRet (caller : Loaded im (modeCode m) p) (helpers : ModeHelpers im m p) :
    ThroughRet im (modeCode m) p := by
  unfold ModeHelpers at helpers
  unfold modeCode at caller ⊢
  split at helpers
  · next eq =>
    rw [ite_eq_left eq] at caller ⊢
    obtain ⟨_, layout, ret⟩ := ctrLayout caller helpers
    exact (layout.lifts (by decide +kernel)).routine ret
  · next ne =>
    rw [ite_eq_right ne] at caller ⊢
    exact cbcThroughRet caller helpers.1 helpers.2

/-- A shared public layout gives identical fetch and data traces, with
each caller's own output blocks, final IV and return address. -/
theorem vpaesModeSail {a b : Machine} {s' : State} {l : _root_.rind.aarch64.vpaes.Layout}
    {ks ks' : List rind.vale.Quad32} (caller : Loaded im (modeCode l.mode) a.pc)
    (helpers : ModeHelpers im l.mode a.pc) (pc : b.pc = a.pc)
    (pre : ModePre ⟨l, ks, s⟩) (pre' : ModePre ⟨l, ks', s'⟩)
    (rel : RindRelated s a) (rel' : RindRelated s' b)
    (sym : s.vg.syms = im.symbols) (sym' : s'.vg.syms = im.symbols) :
    Paired (SailExec im) a b (ModePost ⟨l, ks, s⟩) (ModePost ⟨l, ks', s'⟩) :=
  (modeThroughRet caller helpers).paired pc rel rel' sym sym'
    (ModePost ⟨l, ks, s⟩) (ModePost ⟨l, ks', s'⟩) (vpaesModeInputs pre) (vpaesModeInputs pre')

/-- When each BL encodes its callee's address, the paired calls are the
machines' own word-by-word runs. -/
theorem vpaesModeDirect {a b : Machine} {s' : State} {l : _root_.rind.aarch64.vpaes.Layout}
    {ks ks' : List rind.vale.Quad32} (caller : Loaded im.direct (modeCode l.mode) a.pc)
    (helpers : ModeHelpers im.direct l.mode a.pc) (pc : b.pc = a.pc)
    (pre : ModePre ⟨l, ks, s⟩) (pre' : ModePre ⟨l, ks', s'⟩)
    (rel : RindRelated s a) (rel' : RindRelated s' b)
    (sym : s.vg.syms = im.symbols) (sym' : s'.vg.syms = im.symbols) :
    Paired im.Runs a b (ModePost ⟨l, ks, s⟩) (ModePost ⟨l, ks', s'⟩) :=
  (vpaesModeSail caller helpers pc pre pre' rel rel' sym sym').direct

/-- Empty calls need no valid data, key or IV pointers. Only CTR uses the stack. -/
theorem vpaesEmptySail {a b : Machine} {s' : State} (caller : Loaded im (modeCode m) a.pc)
    (helpers : ModeHelpers im m a.pc) (pc : b.pc = a.pc)
    (pre : EmptyPre m s) (pre' : EmptyPre m s') (sp : m = .ctr → s.vg.sp = s'.vg.sp)
    (rel : RindRelated s a) (rel' : RindRelated s' b)
    (sym : s.vg.syms = im.symbols) (sym' : s'.vg.syms = im.symbols) :
    Paired (SailExec im) a b (EmptyPost m s) (EmptyPost m s') := by
  refine (modeThroughRet caller helpers).paired pc rel rel' sym sym'
    (EmptyPost m s) (EmptyPost m s') (vpaesEmptyInputs pre) ?_
  have same : emptyTrace m s.vg.sp = emptyTrace m s'.vg.sp := by
    by_cases h : m = .ctr
    · rw [sp h]
    · simp [emptyTrace, h]
  rw [same]
  exact vpaesEmptyInputs pre'

/-- When each BL encodes its callee's address, the paired calls are the
machines' own word-by-word runs. -/
theorem vpaesEmptyDirect {a b : Machine} {s' : State} (caller : Loaded im.direct (modeCode m) a.pc)
    (helpers : ModeHelpers im.direct m a.pc) (pc : b.pc = a.pc)
    (pre : EmptyPre m s) (pre' : EmptyPre m s') (sp : m = .ctr → s.vg.sp = s'.vg.sp)
    (rel : RindRelated s a) (rel' : RindRelated s' b)
    (sym : s.vg.syms = im.symbols) (sym' : s'.vg.syms = im.symbols) :
    Paired im.Runs a b (EmptyPost m s) (EmptyPost m s') :=
  (vpaesEmptySail caller helpers pc pre pre' sp rel rel' sym sym').direct

end Modes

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

/-- info: 'ArmPilot.Routine.pointSelect_preservesX30' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArmPilot.Routine.pointSelect_preservesX30

/-- info: 'ArmPilot.Routine.vpaesModeInputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArmPilot.Routine.vpaesModeInputs

/-- info: 'ArmPilot.Routine.vpaesModeTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArmPilot.Routine.vpaesModeTotal

/-- info: 'ArmPilot.Routine.vpaesEmptyInputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArmPilot.Routine.vpaesEmptyInputs

/-- info: 'ArmPilot.Routine.vpaesEmptyTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArmPilot.Routine.vpaesEmptyTotal
