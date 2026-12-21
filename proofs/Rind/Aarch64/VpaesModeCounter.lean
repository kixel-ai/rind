module
public import Rind.Aarch64.VpaesModeCall
@[expose] public section

/-! CTR's pair loop keeps the second counter in w6. Incrementing
that register and inserting the reversed words leaves the SUBS
flags intact for the public loop branch. -/

open VG VG.AArch64 Rind.AArch64.Vpaes rind.aarch64.asm rind.vale

namespace rind.aarch64.vpaes

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

variable {j : Job} {i : Nat} {s u : S} {pair : Bool}

def bump (pair : Bool) : List Ins := if pair then
  [.vg (.addImm .w .x7 .x6 1), .vg (.addImm .w .x6 .x6 2), .vg (.rev32 .x7 .x7),
    vop (.ins .s4 .v14 3 .x7), .vg (.rev32 .x7 .x6), vop (.ins .s4 .v15 3 .x7)]
  else [.vg (.addImm .w .x6 .x6 1), .vg (.rev32 .x7 .x6), vop (.ins .s4 .v7 3 .x7)]

def initPair : List Ins := [vop (.mov .v15 .v7), vop (.mov .v14 .v7), .vg (.addImm .w .x6 .x6 1),
  .vg (.rev32 .x7 .x6), vop (.ins .s4 .v15 3 .x7)]

structure Changed (s u : S) : Prop where
  regs : Frame s u [.v7,.v14,.v15] [.x6,.x7]
  mem : u.vg.mem = s.vg.mem
  c : u.vg.c = s.vg.c
  z : u.vg.zf = s.vg.zf

theorem AtBlock.bump (p : AtBlock j i s) (m : j.mode = .ctr) (f : Changed s u) : AtBlock j i u := by
  have q := f.regs
  exact ⟨⟨p.toRegs.step q (by simp [m,VReg.index]) (by decide), f.mem.trans p.mem,
    (q.gpr .x1 (by decide)).trans p.dst, (q.gpr .x12 (by decide)).trans p.left⟩,
    (q.gpr .x0 (by decide)).trans p.src⟩

theorem Tested.bump (p : Tested j i s) (m : j.mode = .ctr) (f : Changed s u) : Tested j i u := by
  refine ⟨p.toAtBlock.bump m f, ?_, ?_⟩
  · change some (u.vg.c && !u.vg.zf) = _
    rw [f.c,f.z]; exact p.hi
  · change some (!(u.vg.c && !u.vg.zf)) = _
    rw [f.c,f.z]; exact p.ls

theorem narrow_word (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by simp

theorem bump_run (m : j.mode = .ctr) (h : Carry j i pair s) :
    ∃ u, execBlock I (bump pair) s = some (u,[]) ∧ Changed s u ∧ Carry j (i+batch pair) pair u := by
  unfold Carry at h ⊢
  rw [m] at h
  simp only [m]
  obtain ⟨lo,hi,w⟩ := h
  change (s.vg.gpr .x6).setWidth 32 = _ at w
  cases pair
  · change s.vg.v .v7 = _ at lo
    change (s.vg.gpr .x6).setWidth 32 = countWord j.iv0 i at w
    apply ex_of_eq
    · rw [execBlock_acc]
      a64_run [bump,vop,VG.AArch64.State.read,lo,w,narrow_word,count_add,set_counter]
      rfl
    · rfl
    · refine ⟨⟨by a64_out,rfl,rfl,rfl⟩, ?_, by simp, ?_⟩
      · simp only [input, Bool.false_eq_true, ↓reduceIte, v_setV]; rfl
      · simp only [VG.AArch64.State.read, Size.bits, gpr_setV, gpr_write_w, reduceCtorEq, ↓reduceIte,
          narrow_word]; rfl
  · change s.vg.v .v14 = _ at lo
    have v15 := hi rfl
    change (s.vg.gpr .x6).setWidth 32 = countWord j.iv0 (i+1) at w
    apply ex_of_eq
    · rw [execBlock_acc]
      a64_run [bump,vop,VG.AArch64.State.read,lo,v15,w,narrow_word,count_add,set_counter]
      rfl
    · rfl
    · refine ⟨⟨by a64_out,rfl,rfl,rfl⟩, ?_, fun _ => ?_, ?_⟩
      · simp only [input, ↓reduceIte, v_setV, reduceCtorEq]; rfl
      · simp only [v_setV, ↓reduceIte]; rfl
      · simp only [VG.AArch64.State.read, Size.bits, gpr_setV, gpr_write_w, reduceCtorEq, ↓reduceIte,
          narrow_word]; rfl

theorem init_pair (m : j.mode = .ctr) (p : Live j i false s) :
    ∃ u, execBlock I initPair s = some (u,[]) ∧ Live j i true u := by
  have c := p.carry
  rw [Carry,m] at c
  obtain ⟨lo,_,w⟩ := c
  change s.vg.v .v7 = _ at lo
  change (s.vg.gpr .x6).setWidth 32 = countWord j.iv0 i at w
  suffices ∃ u, execBlock I initPair s = some (u,[]) ∧ Changed s u ∧ Carry j i true u by
    obtain ⟨u,e,f,g⟩ := this
    exact ⟨u,e,p.toAtBlock.bump m f,g⟩
  apply ex_of_eq
  · rw [execBlock_acc]
    a64_run [initPair,vop,VG.AArch64.State.read,lo,w,narrow_word,count_add,set_counter]
    rfl
  · rfl
  · rw [Carry,m]
    refine ⟨⟨by a64_out,rfl,rfl,rfl⟩, ?_, fun _ => ?_, ?_⟩
    · rfl
    · simp only [v_setV, ↓reduceIte]
    · simp only [VG.AArch64.State.read, Size.bits, gpr_setV, gpr_write_w, reduceCtorEq, ↓reduceIte,
        narrow_word]; rfl

end rind.aarch64.vpaes

/-- info: 'rind.aarch64.vpaes.bump_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.bump_run

/-- info: 'rind.aarch64.vpaes.init_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.init_pair
