module
public import Rind.X86_64.Sha2Interleave
import VerifiedGarbage.Proof.Framework.X86_64.Abi
@[expose] public section

/-! # The SHA-2 programs never load MXCSR -/

open VG VG.X86_64 Rind.X86_64.Sha2 rind.x86_64.asm

namespace rind.x86_64.sha2asm

private def keeps : Ins → Bool
  | .vg i => !loadsMxcsr i
  | .push _ | .aluRsp .. | .leaRsp _ | .lea .. | .leaSym .. | .jmpAlign _
  | .cmpByteZero _ | .shrd32Self .. | .xload .. | .movdqaLoad .. | .movdqaStore ..
  | .vmovdqaLoad .l128 .. | .vmovdqaStore .l128 .. => true
  | _ => false

private theorem move {s u : S} {v : Addr} (h : Rind.X86_64.moveSp s v = some u) :
    u.vg.mxcsr = s.vg.mxcsr := by
  simp only [Rind.X86_64.moveSp, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, h⟩ := h
  split at h
  · cases h; rfl
  split at h <;> cases h; rfl

private theorem guard_some {α} {a : Option α} {b : α} {P : Prop} [Decidable P] :
    (if P then a else none) = some b ↔ P ∧ a = some b := by split <;> simp_all

private theorem instr_keeps {s u : S} {i : Ins} (hi : keeps i = true)
    (h : Rind.X86_64.exec i s = some u) : u.vg.mxcsr = s.vg.mxcsr := by
  cases i <;> try contradiction
  case vg =>
    simp only [Rind.X86_64.exec, Option.map_eq_some_iff] at h
    obtain ⟨_, e, rfl⟩ := h
    exact exec_mxcsr (by simpa [keeps] using hi) e
  case leaRsp => exact move h
  case aluRsp =>
    simp only [Rind.X86_64.exec, guard_some, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, h⟩ := h
    have m := move h; exact m
  case push =>
    rw [Rind.X86_64.exec] at h
    split at h <;> [contradiction; skip]
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, State.store64, guard_some, Option.some.injEq] at h
    obtain ⟨_, e, _, ⟨_, rfl⟩, rfl⟩ := h
    have m := move e; exact m
  case' vmovdqaLoad l _ _ => cases l <;> try contradiction
  case' vmovdqaStore l _ _ => cases l <;> try contradiction
  case lea | leaSym =>
    rw [Rind.X86_64.exec] at h
    split at h <;> cases h; rfl
  case jmpAlign => cases h; rfl
  all_goals
    simp only [Rind.X86_64.exec, guard_some, Option.map_eq_some_iff, State.store128, Option.some.injEq] at h
    first
    | obtain ⟨_, _, ⟨_, rfl⟩, rfl⟩ := h; rfl
    | obtain ⟨_, _, _, rfl⟩ := h; rfl

private def preservesControl : Prog I → Bool
  | .block l => l.all keeps
  | .loop body _ => preservesControl body
  | .seq a b => preservesControl a && preservesControl b
  | _ => false

private theorem control {s u : S} {c : Prog I} {t : List Leak} (e : Exec I c s t u)
    (hc : preservesControl c = true) : u.vg.mxcsr = s.vg.mxcsr := by
  induction e with
  | @block l s u t h =>
    have r : Runs l s u := ⟨_, h⟩
    clear h
    change l.all keeps = true at hc
    induction l generalizing s with
    | nil => rw [← runs_nil.mp r]
    | cons i l ih =>
      obtain ⟨w, a, b⟩ := runs_cons.mp r
      simp only [List.all_cons, Bool.and_eq_true] at hc
      exact (ih b hc.2).trans (instr_keeps hc.1 a)
  | seq _ _ a b =>
    simp only [preservesControl, Bool.and_eq_true] at hc
    exact (b hc.2).trans (a hc.1)
  | loopExit _ _ a => exact a hc
  | loopNext _ _ _ a b => exact (b hc).trans (a hc)
  | _ => contradiction

theorem control_unchanged {p : Path} {s u : S} {t : List Leak} (e : Exec I (prog p) s t u) :
    u.vg.mxcsr = s.vg.mxcsr := by
  apply control e
  cases p <;> decide +kernel

end rind.x86_64.sha2asm
