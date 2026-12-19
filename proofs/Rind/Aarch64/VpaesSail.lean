module
import all ArmPilot.Scope
public import Rind.Aarch64.RindWords
public import Rind.Aarch64.RindSail
public import Rind.Aarch64.VpaesBlock

@[expose] public section
open VG Rind.AArch64.Vpaes rind.aarch64.asm rind.vale ArmPilot.Routine

namespace rind.aarch64.vpaes

/-- A CALL26 relocation, possibly through a veneer, and the callee's RET. -/
structure CallSite (im : Image) (pc entry stop : Addr) where
  off : Int
  reach : -2^25 ≤ off ∧ off < 2^25
  fetch : im.fetch pc = (ArmPilot.callWord off).map (BitVec.ofNat 32)
  dest : let via := pc + BitVec.ofInt 64 (4 * off)
         (im.veneerAt via).getD via = entry
  ret : im.fetch stop = some (.ofNat 32 AArch64.retWord)

/-- The entry block is shared by the first round and every back edge.
The initial jump bypasses the body and any alignment padding. -/
structure BlockImage (im : Image) (dec : Bool) (start : Addr) where
  first : Addr
  preheat : Addr
  preheatRet : Addr
  cipher : Addr
  init : Addr
  skip : Addr
  body : Addr
  entry : Addr
  latch : Addr
  coreRet : Addr
  stop : Addr
  save : Placed im [.stpFrame, .movFp, .ld1 1 .b16 .v7 .x0 false] start first
  callPreheat : CallSite im first preheat preheatRet
  tables : Placed im (preheatCode dec) preheat preheatRet
  callCore : CallSite im (first + 4) cipher coreRet
  rounds : Placed im loadRounds cipher init
  beginCore : Placed im (initCode dec false) init skip
  jumpOff : Int
  jumpReach : -2^25 ≤ jumpOff ∧ jumpOff < 2^25
  jumpFetch : im.fetch skip = (Rind.AArch64.jumpWord jumpOff).map (BitVec.ofNat 32)
  jumpTarget : skip + BitVec.ofInt 64 (4 * jumpOff) = entry
  round : Placed im (bodyCode dec false) body entry
  shared : Placed im (entryCode dec false) entry latch
  backOff : Int
  branchReach : -2^18 ≤ backOff ∧ backOff < 2^18
  branchFetch : im.fetch latch =
    (Rind.AArch64.branchWord (.vg (.nonzero .w .x8)) backOff).map (BitVec.ofNat 32)
  back : latch + BitVec.ofInt 64 (4 * backOff) = body
  finish : Placed im (lastCode dec false) (latch + 4) coreRet
  restore : Placed im [.st1 1 .b16 .v0 .x1 false, .restoreFrame16] (first + 4 + 4) stop
  ret : im.fetch stop = some (.ofNat 32 AArch64.retWord)

variable {dec : Bool} {alg : Algorithm} {ks : List Quad32} {s : S} {im : Image} {p : Addr}

theorem BlockImage.lifts (h : BlockImage im dec p) : Lifts im (blockCode dec) p h.stop := by
  have eq : blockCode dec = oneBlock (direction dec) (preheatCode dec) (coreCode dec false) := by
    cases dec <;> rfl
  obtain ⟨j, encJ, go⟩ := ArmPilot.jump _ h.jumpReach
  obtain ⟨w, encB, test⟩ := ArmPilot.branch (.vg (.nonzero .w .x8)) _ h.branchReach
  have fj := h.jumpFetch
  have fb := h.branchFetch
  rw [encJ, Option.map_some, BitVec.ofNat_toNat] at fj
  rw [encB, Option.map_some, BitVec.ofNat_toNat] at fb
  rw [eq, code_eq]
  have shared := h.shared.lifts (supported (by cases dec <;> decide +kernel))
  have round := h.round.lifts (supported (by cases dec <;> decide +kernel))
  have tables := h.tables.lifts (supported (by cases dec <;> decide +kernel))
  have init := h.beginCore.lifts (supported (by cases dec <;> decide +kernel))
  have finish := h.finish.lifts (supported (by cases dec <;> decide +kernel))
  refine (h.save.lifts (supported (by decide +kernel))).seq
    ((Lifts.call _ _ h.callPreheat.reach h.callPreheat.fetch h.callPreheat.dest
      tables h.callPreheat.ret).seq
      ((Lifts.call _ _ h.callCore.reach h.callCore.fetch h.callCore.dest ?_ h.callCore.ret).seq
        (h.restore.lifts (supported (by decide +kernel)))))
  refine (h.rounds.lifts (supported (by decide +kernel))).seq (init.seq (Lifts.seq ?_ finish))
  apply Lifts.jump fj go
  rw [h.jumpTarget]
  apply shared.seq
  apply Lifts.branch fb test
  · rw [h.back]
    exact (round.seq shared).loop fb test h.back
  · exact (Placed.nil _).lifts (supported (by decide))

theorem BlockPre.feed (pre : BlockPre dec alg ks s) (u : ArmPilot.Inputs) :
    BlockPre dec alg ks (ArmPilot.Routine.feed s u) :=
  ⟨⟨pre.constants.readable, pre.constants.row⟩, pre.aligned,
   ⟨pre.schedule.size, pre.schedule.region, pre.schedule.rounds, pre.schedule.key⟩,
   pre.stack, pre.writable, pre.read, pre.write, pre.inputSafe, pre.outputSafe,
   pre.tablesSafe, pre.keySafe⟩

private theorem block_inputs {t b} (pre : BlockPre dec alg ks s)
    (run : Exec I (blockCode dec) s t b) (u : ArmPilot.Inputs) :
    ∃ m, Exec I (blockCode dec) (feed s u) t m ∧ m.vg.gpr .x30 = s.vg.gpr .x30 ∧
      BlockPost dec alg ks s m := by
  obtain ⟨v, m, e, h⟩ := block_run (pre.feed u)
  have pub : Public s (feed s u) := ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  have eq := block_ct dec alg _ _ _ _ _ _ ⟨ks, pre⟩ ⟨ks, pre.feed u⟩ pub run e
  exact ⟨m, eq.symm ▸ e, h.abi.1 .x30 (by decide),
    h.result, h.mem, h.abi, h.fp⟩

/-- Termination, AES result, memory frame, ABI preservation and return to
the original link for both encryption and decryption. -/
theorem block_sail {a : ArmPilot.Machine} (image : BlockImage im dec a.pc)
    (pre : BlockPre dec alg ks s) (rel : ArmPilot.RindRelated s a) (sym : s.vg.syms = im.symbols) :
    ∃ pcs z b, SailExec im a pcs z ∧ ArmPilot.RindRelated b z ∧ z.pc = a.x 30 ∧
      BlockPost dec alg ks s b := by
  obtain ⟨t, b, run, _⟩ := block_run pre
  obtain ⟨_, _, go⟩ := image.lifts.routine image.ret
  obtain ⟨_, _, _, _, path, rb, pc, post, _⟩ :=
    go t (BlockPost dec alg ks s) rel sym rfl (block_inputs pre run)
  exact ⟨_, _, _, path, rb, pc, post⟩

/-- Both runs fetch the same PCs (including each branch and RET) and append
the same element addresses, even for different keys, data and veneer clobbers. -/
theorem block_sail_ct {a b : ArmPilot.Machine} {u : S} {keys : List Quad32}
    (image : BlockImage im dec a.pc) (pc : b.pc = a.pc)
    (pre : BlockPre dec alg ks s) (other : BlockPre dec alg keys u) (pub : Public s u)
    (rel : ArmPilot.RindRelated s a) (rel' : ArmPilot.RindRelated u b)
    (sym : s.vg.syms = im.symbols) (sym' : u.vg.syms = im.symbols) :
    ∃ pcs data x y, SailExec im a pcs x ∧ SailExec im b pcs y ∧
      x.trace = a.trace ++ data ∧ y.trace = b.trace ++ data ∧ x.pc = a.x 30 ∧ y.pc = b.x 30 := by
  obtain ⟨t, _, run, _⟩ := block_run pre
  obtain ⟨v, _, run', _⟩ := block_run other
  have eq := block_ct dec alg _ _ _ _ _ _ ⟨ks, pre⟩ ⟨keys, other⟩ pub run run'
  subst v
  obtain ⟨_, unique, go⟩ := image.lifts.routine image.ret
  obtain ⟨l, x, _, _, e, _, lr, _, obs, trace⟩ :=
    go t (BlockPost dec alg ks s) rel sym rfl (block_inputs pre run)
  obtain ⟨k, y, _, _, f, _, lr', _, obs', trace'⟩ :=
    go t (BlockPost dec alg keys u) rel' sym' pc (block_inputs other run')
  obtain ⟨rfl, rfl, _⟩ := unique obs obs' (a := []) (b := []) rfl
  exact ⟨_, _, _, _, e, f, trace, trace', lr, lr'⟩

/-! The canonical block run also supplies the checked link-register
preservation needed by `Lifts.routine`. Constant-time equates its trace with
every run from the same precondition, and determinism then equates the final
states. -/
theorem block_preserves_x30 (dec : Bool) (alg : Algorithm) (ks : List Quad32) :
    PreservesX30 (blockCode dec) (fun s => BlockPre dec alg ks s) := by
  intro s t b pre run
  obtain ⟨t', v, canonical, post⟩ := block_run pre
  have trace : t' = t := by
    exact block_ct dec alg _ _ _ _ _ _ ⟨ks, pre⟩ ⟨ks, pre⟩
      ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ canonical run
  rw [trace] at canonical
  obtain ⟨_, rfl⟩ := Exec.det canonical run
  exact post.abi.1 .x30 (by decide)

end rind.aarch64.vpaes
