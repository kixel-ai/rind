module
import all ArmPilot.Scope
public import Rind.Aarch64.Dit
public import Rind.Aarch64.RindSail
public import Rind.Aarch64.SailRun
public import Rind.Aarch64.VpaesBlock
public import Rind.Aarch64.VpaesPlacement

@[expose] public section
open VG Rind.AArch64.Vpaes rind.aarch64.asm rind.vale ArmPilot.Routine

namespace ArmPilot.Routine

variable {im : Image} {p : Addr}

/-- A BL's field is `callWord`'s offset, read without a veneer. -/
theorem LinkedCode.direct {c : Prog Rind.AArch64.isa} (h : LinkedCode im c p) : Loaded im.direct c p where
  plain := h.plain
  address := h.address
  call _ _ at' := h.branch at'

/-- A function `c` calls, at its symbol. -/
theorem LoadedCalls.helperOf {c body : Prog Rind.AArch64.isa} {f : String} (h : LoadedCalls im c p)
    (mem : (f, body) ∈ c.calls) : Loaded im.direct body (im.symbols f) :=
  (h.callee _ mem).direct

theorem LoadedCalls.helper {c body : Prog Rind.AArch64.isa} {f : String} {k : Nat}
    (h : LoadedCalls im c p) (at' : c.calls[k]? = some (f, body)) :
    Loaded im.direct body (im.symbols f) :=
  h.helperOf (List.mem_of_getElem? at')

end ArmPilot.Routine

namespace rind.aarch64.dit

/-- `P`, with the DIT of `s`. -/
def Kept (s : S) (P : S → Prop) (v : S) : Prop := P v ∧ v.vg.dit = s.vg.dit

theorem Kept.of {c : Prog I} {s : S} {t : List Leak} {P : S → Prop}
    (h : ∀ u : ArmPilot.Inputs, ∃ v, Exec I c (feed s u) t v ∧ v.vg.gpr .x30 = s.vg.gpr .x30 ∧ P v)
    (hc : c.allInstrs keeps = true) (u : ArmPilot.Inputs) :
    ∃ v, Exec I c (feed s u) t v ∧ v.vg.gpr .x30 = s.vg.gpr .x30 ∧ Kept s P v :=
  let ⟨v, run, ret, post⟩ := h u
  ⟨v, run, ret, post, (kept hc run).trans rfl⟩

end rind.aarch64.dit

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

/-- Both runs fetch the same PCs (including each branch and RET) and append
the same element addresses, even for different keys, data and veneer clobbers.
Each returns its own result with the memory and ABI guarantees, and its caller's DIT. -/
theorem block_sail_ct {a b : ArmPilot.Machine} {u : S} {keys : List Quad32}
    (caller : Loaded im (blockCode dec) a.pc)
    (helpers : if dec then DecryptHelpers im else EncryptHelpers im) (pc : b.pc = a.pc)
    (pre : BlockPre dec alg ks s) (other : BlockPre dec alg keys u) (pub : Public s u)
    (rel : ArmPilot.RindRelated s a) (rel' : ArmPilot.RindRelated u b)
    (sym : s.vg.syms = im.symbols) (sym' : u.vg.syms = im.symbols) :
    Paired (SailExec im) a b (dit.Kept s (BlockPost dec alg ks s)) (dit.Kept u (BlockPost dec alg keys u)) := by
  obtain ⟨t, _, run, _⟩ := block_run pre
  obtain ⟨v, _, run', _⟩ := block_run other
  obtain rfl := block_ct dec alg _ _ _ _ _ _ ⟨ks, pre⟩ ⟨keys, other⟩ pub run run'
  have keeps : (blockCode dec).allInstrs dit.keeps = true := by cases dec <;> decide +kernel
  exact (blockThroughRet caller helpers).paired pc rel rel' sym sym' _ _
    (dit.Kept.of (block_inputs pre run) keeps) (dit.Kept.of (block_inputs other run') keeps)

/-- When both BLs encode their callees' addresses, the paired calls are the
machines' own word-by-word runs. -/
theorem block_direct {a b : ArmPilot.Machine} {u : S} {keys : List Quad32}
    (loaded : LoadedCalls im (blockCode dec) a.pc) (pc : b.pc = a.pc)
    (pre : BlockPre dec alg ks s) (other : BlockPre dec alg keys u) (pub : Public s u)
    (rel : ArmPilot.RindRelated s a) (rel' : ArmPilot.RindRelated u b)
    (sym : s.vg.syms = im.symbols) (sym' : u.vg.syms = im.symbols) :
    Paired im.Runs a b (dit.Kept s (BlockPost dec alg ks s)) (dit.Kept u (BlockPost dec alg keys u)) := by
  refine (block_sail_ct loaded.direct ?_ pc pre other pub rel rel' sym sym').direct
  cases dec
  · exact ⟨loaded.helper (k := 0) rfl, loaded.helper (k := 1) rfl⟩
  · exact ⟨loaded.helper (k := 0) rfl, loaded.helper (k := 1) rfl⟩

end rind.aarch64.vpaes
