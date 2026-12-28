module
public import Rind.Aarch64.Asm
public import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.Inline
@[expose] public section

/-! # Programs that never write PSTATE.DIT return with the caller's -/

open VG VG.AArch64 rind.aarch64.asm

namespace rind.aarch64.dit

/-- A check that this instruction leaves DIT alone. -/
def keeps : Ins → Bool
  | .vg i => !i.writesDit
  | .stpFrame | .movFp | .ldrFp | .ld1 .. | .st1 .. | .stpDPre .. | .stpD .. | .ldpD .. | .ldpDPost ..
  | .ldrQPost .. | .saveFrame128 | .restoreFrame128 | .subSp16 | .addSp16 | .ldpW .. | .ldpWPost .. | .stpW ..
  | .ldrFrame .. | .strFrame .. | .ldpFrame .. | .stpFrameAt .. | .ldrWPost .. | .addLsl .. | .bicW ..
  | .eorLsrW .. | .cmpReg .. | .adrOffset .. | .moviB .. | .movReg .. | .andImm .. | .eorImm .. | .subsImm ..
  | .cmpImmW .. | .tstBit .. | .restoreFrame16 | .ld4r .. | .cmpImm .. | .addsImm .. | .adcZr .. | .neg ..
  | .ldpPost .. | .ldrbReg .. | .ldrbPreDec .. | .strbPostInc .. | .umovB .. => true
  | _ => false

private theorem loads {g g' : VG.AArch64.State} : ∀ {k : Nat} {t : VReg} {a : Addr},
    Rind.AArch64.ldVecs g a t k = some g' → g'.dit = g.dit
  | 0, _, _, h => by cases h; rfl
  | k + 1, t, a, h => by
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact (loads h).trans rfl

private theorem loadReps {g g' : VG.AArch64.State} : ∀ {k : Nat} {t : VReg} {a : Addr},
    Rind.AArch64.ldReps g a t k = some g' → g'.dit = g.dit
  | 0, _, _, h => by cases h; rfl
  | k + 1, t, a, h => by
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact (loadReps h).trans rfl

private theorem stored {g g' : VG.AArch64.State} {a : Addr} {n : Nat} {v} (h : g.store a n v = some g') :
    g'.dit = g.dit := by
  unfold VG.AArch64.State.store at h
  split at h <;> cases h; rfl

private theorem stores {g g' : VG.AArch64.State} : ∀ {k : Nat} {t : VReg} {a : Addr},
    Rind.AArch64.stVecs g a t k = some g' → g'.dit = g.dit
  | 0, _, _, h => by cases h; rfl
  | k + 1, t, a, h => by
    obtain ⟨_, first, h⟩ := Option.bind_eq_some_iff.mp h
    exact (stores h).trans (stored first)

private theorem instr_keeps {s u : S} {i : Ins} (hi : keeps i = true) (h : Rind.AArch64.exec i s = some u) :
    u.vg.dit = s.vg.dit := by
  cases i <;> try contradiction
  case vg =>
    obtain ⟨_, e, rfl⟩ := Option.map_eq_some_iff.mp h
    exact exec_dit (by simpa [keeps] using hi) e
  all_goals
    simp only [Rind.AArch64.exec, Rind.AArch64.loadPairW, Rind.AArch64.ldD, Rind.AArch64.stD, Rind.AArch64.advance,
      Option.map_eq_some_iff, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
      Option.ite_none_left_eq_some, Option.pure_def, Option.some.injEq] at h
    grind [→ loads, → loadReps, → stores, → stored, VG.AArch64.State.write, VG.AArch64.State.setV,
      VG.AArch64.State.flagsAdd, VG.AArch64.State.addWithCarry]

/-- A call and its return leave DIT alone. -/
private theorem call_keeps {s s₁ s₂ u : S} (call : I.call s = some s₁) (ret : I.ret s₁ s₂ = some u)
    (body : s₂.vg.dit = s₁.vg.dit) : u.vg.dit = s.vg.dit := by
  cases call
  obtain ⟨g, eq, rfl⟩ := Option.map_eq_some_iff.mp ret
  unfold VG.AArch64.ret at eq
  split at eq <;> cases eq
  exact body

/-- A program whose instructions, with those of every function it calls, pass the check returns with the caller's
DIT. -/
theorem kept {c : Prog I} (hc : c.allInstrs keeps = true) {s u : S} {t : List Leak} (e : Exec I c s t u) :
    u.vg.dit = s.vg.dit := by
  rw [Code.allInstrs_eq, List.all_eq_true] at hc
  exact Exec.keep (M := I) (·.vg.dit) instr_keeps (fun _ h => nomatch h) hc (.inr fun _ _ _ _ => call_keeps) e

end rind.aarch64.dit
