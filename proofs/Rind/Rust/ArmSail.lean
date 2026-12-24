module
public import Rind.Rust.Arm
public import ArmPilot.Block

@[expose] public section
namespace Rind.Rust.Arm
open VG ArmPilot

/-- Run the emitted copy through RET from its buffer contract alone. -/
theorem copy_sail {s : S} {a : Machine} (pre : CopyPre s) (rel : RindRelated s a) :
    ∃ ws b u xs, Rind.AArch64.function armCopy = some (ws, []) ∧ sailBlock ws a = some b ∧
      RindRelated u b ∧ Preserved s u ∧
      Copy (a.x 0) (a.x 2) (a.x 1) a.mem b.mem ∧
      copyTrace a.sp (a.x 2) (a.x 1) = xs.map Leak.addr ∧ Effects a b xs (a.x 30) := by
  obtain ⟨u, run, saved, copied⟩ := copy_run s pre
  obtain ⟨ws, b, xs, image, steps, result, trace, effects⟩ := ArmPilot.armCopy rel run
  have lr := saved.1.2.1 .x30 (by decide)
  have x0 : a.x 0 = s.vg.gpr .x0 := rel.gpr .x0
  have x1 : a.x 1 = s.vg.gpr .x1 := rel.gpr .x1
  have x2 : a.x 2 = s.vg.gpr .x2 := rel.gpr .x2
  have x30 : a.x 30 = s.vg.gpr .x30 := rel.gpr .x30
  rw [x0, x1, x2, x30, rel.mem, rel.sp, ← lr]
  exact ⟨ws, b, u, xs, image, steps, result, saved, result.mem.symm ▸ copied, trace, effects⟩

/-- The address suffix is public even with independent initial traces and copy masks. -/
theorem copy_sail_ct {s u : S} {a b : Machine} (p : CopyPre s) (q : CopyPre u)
    (r : RindRelated s a) (v : RindRelated u b)
    (same : s.vg.sp = u.vg.sp ∧ s.vg.gpr .x2 = u.vg.gpr .x2 ∧ s.vg.gpr .x1 = u.vg.gpr .x1) :
    ∃ ws c d xs, Rind.AArch64.function armCopy = some (ws, []) ∧
      sailBlock ws a = some c ∧ sailBlock ws b = some d ∧
      c.trace = a.trace ++ xs ∧ d.trace = b.trace ++ xs := by
  obtain ⟨_, e, _⟩ := copy_run s p
  obtain ⟨_, f, _⟩ := copy_run u q
  exact armCopy_leakage copy_ct p q same r v e f

end Rind.Rust.Arm
