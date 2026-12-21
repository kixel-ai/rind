module
import all ArmPilot.Scope
public import Rind.Aarch64.RindSail
public import Rind.Aarch64.VpaesBlock
public import Rind.Aarch64.VpaesPlacement

@[expose] public section
open VG Rind.AArch64.Vpaes rind.aarch64.asm rind.vale ArmPilot.Routine

namespace rind.aarch64.vpaes

variable {dec : Bool} {alg : Algorithm} {ks : List Quad32} {s : S} {im : Image}

/-- Resolve both calls and the outer return from the emitted wrapper. -/
private theorem blockThroughRet {p : Addr} (caller : Loaded im (blockCode dec) p)
    (helpers : if dec then DecryptHelpers im else EncryptHelpers im) :
    ThroughRet im (blockCode dec) p := by
  obtain ⟨_, layout, ret⟩ := blockLayout dec caller helpers
  exact (layout.lifts (by cases dec <;> decide +kernel)).routine ret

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
theorem block_sail {a : ArmPilot.Machine} (caller : Loaded im (blockCode dec) a.pc)
    (helpers : if dec then DecryptHelpers im else EncryptHelpers im)
    (pre : BlockPre dec alg ks s) (rel : ArmPilot.RindRelated s a) (sym : s.vg.syms = im.symbols) :
    ∃ pcs z b, SailExec im a pcs z ∧ ArmPilot.RindRelated b z ∧ z.pc = a.x 30 ∧
      BlockPost dec alg ks s b := by
  obtain ⟨t, b, run, _⟩ := block_run pre
  obtain ⟨_, _, go⟩ := blockThroughRet caller helpers
  obtain ⟨_, _, _, _, path, rb, pc, post, _⟩ :=
    go t (BlockPost dec alg ks s) rel sym rfl (block_inputs pre run)
  exact ⟨_, _, _, path, rb, pc, post⟩

/-- Both runs fetch the same PCs (including each branch and RET) and append
the same element addresses, even for different keys, data and veneer clobbers. -/
theorem block_sail_ct {a b : ArmPilot.Machine} {u : S} {keys : List Quad32}
    (caller : Loaded im (blockCode dec) a.pc)
    (helpers : if dec then DecryptHelpers im else EncryptHelpers im) (pc : b.pc = a.pc)
    (pre : BlockPre dec alg ks s) (other : BlockPre dec alg keys u) (pub : Public s u)
    (rel : ArmPilot.RindRelated s a) (rel' : ArmPilot.RindRelated u b)
    (sym : s.vg.syms = im.symbols) (sym' : u.vg.syms = im.symbols) :
    ∃ pcs data x y, SailExec im a pcs x ∧ SailExec im b pcs y ∧
      x.trace = a.trace ++ data ∧ y.trace = b.trace ++ data ∧ x.pc = a.x 30 ∧ y.pc = b.x 30 := by
  obtain ⟨t, _, run, _⟩ := block_run pre
  obtain ⟨v, _, run', _⟩ := block_run other
  have eq := block_ct dec alg _ _ _ _ _ _ ⟨ks, pre⟩ ⟨keys, other⟩ pub run run'
  subst v
  obtain ⟨_, unique, go⟩ := blockThroughRet caller helpers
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
