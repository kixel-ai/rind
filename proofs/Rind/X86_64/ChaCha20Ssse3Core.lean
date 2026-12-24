module
public import Rind.X86_64.ChaCha20Ssse3Finish
@[expose] public section

/-! From the four initial states to the dispatch on the remaining length. -/

open VG VG.X86_64 rind.x86_64.asm rind.spec
open rind.x86_64.chacha20poly1305asm
open Rind.X86_64.ChaCha20Ssse3 hiding rot16

namespace rind.x86_64.chacha20ssse3

set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option pp.deepTerms false

def initial (p : Nat → V) (r : XReg) : V :=
  match r with
  | .xmm7 => p 11
  | _ => work p (p 10) r

/-- Before the common entry, only the counters still need saving. -/
structure Ready (g : State) (p : Nat → V) : Prop where
  slots : Slots g
  masks : RoundAccess g
  counterSep : ∀ r ∈ [Reg.r10, .r11], Sep 16 (g.gpr .rsp + 256) (g.gpr r)
  regs : g.xmm = initial p
  saved : ∀ d : Addr, 64 ≤ d.toNat ∧ d.toNat ≤ 304 ∧ d.toNat % 16 = 0 → d ≠ 256 →
    g.mem.readW (g.gpr .rsp + d) 128 = p (d.toNat / 16 - 4)

def entryMem (g : State) (p : Nat → V) : Mem :=
  ((g.mem.writeW (g.gpr .rsp + 32) (p 10)).writeW (g.gpr .rsp + 48) (p 11)).writeW
    (g.gpr .rsp + 256) (p 12)

def entered (s : S) (p : Nat → V) : S :=
  {s with vg := {(s.vg.setReg .rax 10) with xmm := work p (p 10), mem := entryMem s.vg p}}

theorem enter_eq (s : S) (p : Nat → V) (h : Ready s.vg p) :
    ∃ t, execBlock I enter s = some (entered s p, t) := by
  obtain ⟨al, rd, val⟩ := h.masks.masks .r10 (by decide)
  have sk32 := skip_store (h.masks.sep 32 (by decide) .r10 (by decide))
  have sk48 := skip_store (h.masks.sep 48 (by decide) .r10 (by decide))
  simp only [↓reduceIte, BitVec.ofNat_eq_ofNat] at val sk32 sk48
  unfold enter
  rw [execBlock_acc]
  have wr32 := h.slots.write 32#64 (by decide)
  frame_run [wr32, h.slots.base, h.slots.write, h.slots.aligned, h.regs, initial, work, al, rd, val,
    sk32, sk48, readSrc32, State.setReg32, gpr_setReg, mem_setReg, wr_setReg, xmm_setReg, srcAddrs]
  simp only [State.store128, wr_setReg, wr_setXmm, wr_withMem, h.slots.write 256#64 (by decide), ↓reduceIte, Option.map_some, execAcc_cons, Rind.X86_64.exec, Rind.X86_64.addrs, execAcc_nil,
    Option.some.injEq, Prod.mk.injEq, exists_eq_right, entered, Rind.X86_64.State.mk.injEq, and_true]
  refine ⟨_, ?_, rfl⟩
  apply eq_of_vec
  · funext r
    cases r <;> simp only [entered, xmm_setReg, xmm_withMem, xmm_setXmm, h.regs, initial, work,
      reduceCtorEq, ↓reduceIte]
  · rfl
  · rfl
  · rfl

theorem enter_ready (s : S) (p : Nat → V) (h : Ready s.vg p) :
    RoundAccess (entered s p).vg ∧ Working (entered s p).vg p ∧ Saved (entered s p).vg p := by
  refine ⟨⟨?_, h.masks.slots, ?_⟩, ⟨⟨p 10, rfl⟩, ?_, ?_⟩, ?_⟩
  · intro r hr
    have eq := h.masks.masks r hr
    have keep : (entryMem s.vg p).readW (s.vg.gpr r) 128 = s.vg.mem.readW (s.vg.gpr r) 128 := by
      rw [entryMem, skip_store (h.counterSep r hr), skip_store (h.masks.sep 48 (by decide) r hr),
        skip_store (h.masks.sep 32 (by decide) r hr)]
    rw [← keep] at eq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact eq
  · intro d hd r hr
    have sep := h.masks.sep d hd r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact sep
  · change (entryMem s.vg p).readW (s.vg.gpr .rsp + 32) 128 = _
    rw [entryMem, skip_slot _ 256 32 (by unfold chacha20poly1305asm.Sep; decide),
      skip_slot _ 48 32 (by unfold chacha20poly1305asm.Sep; decide), readW_writeW_128]
  · change (entryMem s.vg p).readW (s.vg.gpr .rsp + 48) 128 = _
    rw [entryMem, skip_slot _ 256 48 (by unfold chacha20poly1305asm.Sep; decide), readW_writeW_128]
  · intro d hd
    change (entryMem s.vg p).readW (s.vg.gpr .rsp + d) 128 = _
    by_cases e : d = 256
    · subst d; rw [entryMem, readW_writeW_128]; rfl
    have sep (i : Addr) (hi : i.toNat % 16 = 0) (hb : i.toNat ≤ 256) (ne : d ≠ i) :
        Sep 16 i d := by
      simp only [chacha20poly1305asm.Sep, BitVec.toNat_sub]
      rw [ne_eq, ← BitVec.toNat_inj] at ne
      omega
    rw [entryMem, skip_slot _ 256 d (sep _ (by decide) (by decide) e),
      skip_slot _ 48 d (sep _ (by decide) (by decide) (by intro he; subst d; revert hd; decide)),
      skip_slot _ 32 d (sep _ (by decide) (by decide) (by intro he; subst d; revert hd; decide)),
      h.saved d hd e]

theorem RoundFrame.slots {s u : S} (fr : RoundFrame s u) (hs : Slots s.vg) : Slots u.vg := by
  have rd : u.vg.rd = s.vg.rd := congrArg (fun x => x.2.2.2.2.2.1) fr.rest
  constructor <;> rw [fr.regs .rsp (by decide)]
  · rw [fr.regs .rcx (by decide), hs.base]
  · exact hs.aligned
  · rw [rd, fr.wr]; exact hs.read
  · rw [fr.wr]; exact hs.write

theorem RoundFrame.saved {s u : S} (fr : RoundFrame s u) {p : Nat → V} (hs : Saved s.vg p) :
    Saved u.vg p := by
  intro d hd
  rw [fr.regs .rsp (by decide), ← hs d hd]
  apply Mem.readW_congr
  intro i hi
  apply fr.mem
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  simp only [Region.Contains, BitVec.add_assoc, add_sub_left, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The dispatch sees four independent keystream blocks, with their first
rows in the spill slots and the remaining rows in registers. -/
structure Output (g : State) (f : Four) : Prop where
  rows : ∀ r v, outputReg f r = some v → g.xmm r = v
  first : ∀ i < 4, g.mem.readW (g.gpr .rsp + BitVec.ofNat 64 (16*i)) 128 = streamRow f i 0

theorem output_first (g : State) (f : Four) (i : Nat) (hi : i < 4) :
    (outputMem g f).readW (g.gpr .rsp + BitVec.ofNat 64 (16*i)) 128 = streamRow f i 0 := by
  have skip (k : Addr) (h : Sep 16 k 0) := skip_slot (g.gpr .rsp) k 0 h
  simp only [add_zero] at skip
  interval_cases i <;> simp (disch := unfold chacha20poly1305asm.Sep; decide) only [outputMem, save4,
    Nat.reduceMul, ← BitVec.ofNat_eq_ofNat, BitVec.add_zero, add_zero, skip_slot, skip, readW_writeW_128]

/-- The common path runs exactly ten double rounds. CMP chooses the
four-block store precisely when there are at least 256 bytes left. -/
theorem core_run (s : S) (f : Four) (hf : ∀ i, (f i).length = 16) (h : Ready s.vg (packed f)) :
    ∃ u t, Exec I (piece .core).1 s t u ∧ RoundFrame (entered s (packed f)) u ∧
      Saved u.vg (packed f) ∧ Output u.vg f ∧ I.eval (.vg .b) u = some (decide ((s.vg.gpr .rdx).toNat < 256)) := by
  obtain ⟨t₁, h₁⟩ := enter_eq s _ h
  obtain ⟨ha, hw, saved⟩ := enter_ready s _ h
  obtain ⟨v, t₂, h₂, fr, hv⟩ := rounds_run _ f hf ha hw 9 rfl (by decide)
  obtain ⟨regs, t₃, h₃, hr⟩ := finish_run v f hf (fr.slots ⟨h.slots.base, h.slots.aligned, h.slots.read, h.slots.write⟩) (fr.saved saved) hv
  let u : S := {v with vg := compareLen {v.vg with xmm := regs, mem := outputMem v.vg f} 256}
  have last : RoundFrame v u := ⟨fun _ _ => rfl, rfl, rfl, rfl, save4_frame _ _ _ _ _ _⟩
  refine ⟨u, t₁ ++ (t₂ ++ t₃), .seq (.block h₁) (.seq h₂ (.block h₃)), fr.trans last,
    (fr.trans last).saved saved, ⟨hr, output_first _ _⟩, ?_⟩
  change some (decide ((v.vg.gpr .rdx).toNat < 256)) = _
  rw [fr.regs .rdx (by decide)]
  rfl

end rind.x86_64.chacha20ssse3

/-- info: 'rind.x86_64.chacha20ssse3.core_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20ssse3.core_run
