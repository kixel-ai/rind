module
public import Rind.X86_64.Kraken.State

@[expose] public section
namespace Rind.X86_64.Ground

def vgCC : VG.X86_64.Cond → CondCode
  | .e => .z | .ne => .nz | .b => .c | .ae => .nc

/-- RCX tests have no CMOV encoding. -/
def cc : Cond → Option CondCode
  | .vg c => some (vgCC c)
  | .a => some .a | .be => some .be | .g => some .g
  | .ge => some .ge | .l => some .l | .le => some .le
  | .rcxz | .rcxnz => none

theorem Related.vgCC {s : Cpu} {k : MachineData} (h : Related s k)
    (c : VG.X86_64.Cond) (b : Bool) (e : VG.X86_64.eval c s = some b) :
    (Ground.vgCC c).interp k.status = b := by
  cases c <;> simp only [VG.X86_64.eval, Option.map_eq_some_iff] at e
  · exact h.zf _ e
  · obtain ⟨v, hv, rfl⟩ := e
    simp [Ground.vgCC, CondCode.interp, h.zf _ hv]
  · exact h.cf _ e
  · obtain ⟨v, hv, rfl⟩ := e
    simp [Ground.vgCC, CondCode.interp, h.cf _ hv]

theorem Related.cc {s : Cpu} {k : MachineData} (h : Related s k)
    (c : Cond) (j : CondCode) (hc : Ground.cc c = some j) (b : Bool) (e : eval c s = some b) :
    j.interp k.status = b := by
  cases c <;> simp only [Ground.cc, Option.some.injEq, reduceCtorEq] at hc <;> cases hc
  · exact h.vgCC _ b e
  all_goals
    simp only [eval, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    rcases e with ⟨x, hx, y, hy, hxy⟩
    first
    | obtain ⟨z, hz, rfl⟩ := hxy
      simp [CondCode.interp, h.zf _ hx, h.sf _ hy, h.of _ hz, Bool.or_comm]
    | subst b
      first
      | simp [CondCode.interp, h.cf _ hx, h.zf _ hy]
      | simp [CondCode.interp, h.sf _ hx, h.of _ hy]

def conditional (code : CondCode) (d r : Gpr) : _root_.Instr :=
  .regular .W64 .W64 (.cmovcc code (g d) (.reg (g r)))

theorem Related.same {s : Cpu} {k : MachineData} (h : Related s k) (d : Gpr) :
    Related s (k.setReg (g d) (s.gpr d)) := by
  have same : s.setReg d (s.gpr d) = s := by
    simp [VG.X86_64.State.setReg, show (fun a => if a = d then s.gpr d else s.gpr a) = s.gpr by
      funext a; split <;> simp_all]
  have unchanged := h.write d (s.gpr d)
  rw [same] at unchanged
  exact unchanged

private theorem conditional_step {s : Cpu} {k : MachineData} (h : Related s k)
    (code : CondCode) (d r : Gpr) (b : Bool) (hc : code.interp k.status = b) :
    Step (conditional code d r) k (if b then s.setReg d (s.gpr r) else s) := by
  intro _ p
  simp only [conditional, Instr.interp, Kraken.Effects.All, Operation.interp, RegOrMem.interp,
    h.read64, hc, true_and]
  cases b
  · exact ⟨rfl, rfl, h.same d⟩
  · exact ⟨rfl, rfl, h.write d _⟩

theorem vgCmov (c : VG.X86_64.Cond) (d r : Gpr) :
    Refines (.cmov c d (.reg r)) (conditional (vgCC c) d r) := by
  intro s t k h e
  change (VG.X86_64.eval c s).map (fun b => if b then s.setReg d (s.gpr r) else s) = some t at e
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp e
  exact ⟨by cases b <;> rfl, by cases b <;> rfl, conditional_step h _ d r b (h.vgCC c b hb)⟩

theorem cmov (c : Cond) (j : CondCode) (hc : cc c = some j) (d r : Gpr) :
    RindRefines (.cmov c d r) (conditional j d r) := by
  intro s t k h e
  simp only [exec, Option.map_eq_some_iff] at e
  obtain ⟨b, hb, rfl⟩ := e
  have step : Step (conditional j d r) k (if b then s.vg.setReg d (s.vg.gpr r) else s.vg) :=
    conditional_step h j d r b (h.cc c j hc b hb)
  cases b <;> exact ⟨rfl, rfl, rfl, rfl, step⟩

end Rind.X86_64.Ground
