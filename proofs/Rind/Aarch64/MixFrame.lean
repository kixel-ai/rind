module
public import Rind.Aarch64.MixStep
@[expose] public section

open VG VG.AArch64 Rind.AArch64.MixAdd rind.aarch64.asm
namespace rind.aarch64.mix

def start (c : Curve) (s : S) : S :=
  let g := (atSp s (args c s).stack).vg
  { s with vg := ((g.write .x c.dst (g.gpr .x0)).write .x c.jac (g.gpr .x1)).write .x c.aff (g.gpr .x2) }

variable {s u : S} {c : Curve}

theorem ready (h : Pre c s) : Ready c (args c s) (start c s) := by
  have al := h.aligned
  refine ⟨⟨h.rd, h.wr, h.sep⟩, rfl, ?_, ?_⟩
  · change (s.vg.sp - BitVec.ofNat 64 (size c)).toNat % 16 = 0
    cases c; simp [size, BitVec.toNat_sub]; omega
  · intro k hk
    cases c; cases k <;> first | contradiction | rfl

theorem enter (c : Curve) (s : S) :
    execBlock I (save c ++ pointers c) s = some (start c s, []) := by cases c; rfl

theorem leave (h : Pre c s) (f : Frame (start c s) u [] (temps c)) :
    execBlock I (restore c) u = some (atSp u s.vg.sp, []) := by
  have sp := ((ready h).frame f).sp
  cases c
  change u.vg.sp = s.vg.sp - 192 at sp
  have e : u.vg.sp + BitVec.ofNat 64 (192 : Fin 4096).val = s.vg.sp := by rw [sp]; bv_omega
  simp only [restore, execBlock, I, Rind.AArch64.exec, e, Rind.AArch64.addrs, atSp,
    Option.map_some, List.map_nil, List.nil_append]

theorem finish_frame (f : Frame (start c s) u [] (temps c)) :
    Frame s (atSp u s.vg.sp) [] volatileRegs := by
  refine ⟨?_, fun r hr => f.v r hr, rfl, f.others, f.x29⟩
  intro r hr
  cases c
  cases r <;> simp [volatileRegs] at hr
  all_goals exact f.gpr _ (by decide)

end rind.aarch64.mix
