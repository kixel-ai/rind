module
public import RindIsa.AArch64
@[expose] public section

/-! A register-only frame preserves flags and memory too. -/

open VG VG.AArch64
namespace rind.aarch64.registers

/-- What no instruction of a block changes, of VG's part of the state. -/
def others (g : VG.AArch64.State) :=
  (g.sp, g.c, g.nf, g.zf, g.vf, g.dit, g.mem, g.rd, g.wr, g.unknowns, g.syms)

/-- `s'` is `s` but for the vector registers `vs` and general ones `gs`. -/
structure Frame (s s' : Rind.AArch64.State) (vs : List VReg) (gs : List Reg) : Prop where
  v : ∀ r, r ∉ vs → s'.vg.v r = s.vg.v r
  gpr : ∀ r, r ∉ gs → s'.vg.gpr r = s.vg.gpr r
  others : others s'.vg = others s.vg
  x29 : s'.x29 = s.x29

@[simp] theorem setV_others (g : VG.AArch64.State) (r : VReg) (x : BitVec 128) :
    others (g.setV r x) = others g := rfl
@[simp] theorem write_others (g : VG.AArch64.State) (sz : Size) (r : Reg) (x : BitVec sz.bits) :
    others (g.write sz r x) = others g := rfl

theorem Frame.refl (s : Rind.AArch64.State) (vs gs) : Frame s s vs gs :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

theorem Frame.trans {s₁ s₂ s₃ : Rind.AArch64.State} {vs gs} (h₁ : Frame s₁ s₂ vs gs)
    (h₂ : Frame s₂ s₃ vs gs) : Frame s₁ s₃ vs gs :=
  ⟨fun r hr => (h₂.v r hr).trans (h₁.v r hr), fun r hr => (h₂.gpr r hr).trans (h₁.gpr r hr),
    h₂.others.trans h₁.others, h₂.x29.trans h₁.x29⟩

theorem Frame.mono {s s' : Rind.AArch64.State} {vs gs vs' gs'} (h : Frame s s' vs gs)
    (hv : ∀ r ∈ vs, r ∈ vs') (hg : ∀ r ∈ gs, r ∈ gs') : Frame s s' vs' gs' :=
  ⟨fun r hr => h.v r fun m => hr (hv r m), fun r hr => h.gpr r fun m => hr (hg r m), h.others, h.x29⟩

theorem Frame.mem {s s' : Rind.AArch64.State} {vs gs} (h : Frame s s' vs gs) : s'.vg.mem = s.vg.mem :=
  congrArg (fun o => o.2.2.2.2.2.2.1) h.others
theorem Frame.rd {s s' : Rind.AArch64.State} {vs gs} (h : Frame s s' vs gs) : s'.vg.rd = s.vg.rd :=
  congrArg (fun o => o.2.2.2.2.2.2.2.1) h.others
theorem Frame.wr {s s' : Rind.AArch64.State} {vs gs} (h : Frame s s' vs gs) : s'.vg.wr = s.vg.wr :=
  congrArg (fun o => o.2.2.2.2.2.2.2.2.1) h.others
theorem Frame.sp {s s' : Rind.AArch64.State} {vs gs} (h : Frame s s' vs gs) : s'.vg.sp = s.vg.sp :=
  congrArg (fun o => o.1) h.others

end rind.aarch64.registers
