module
public import Rind.X86_64.Asm
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubChecks
import VerifiedGarbage.Proof.Framework.Inline
import VerifiedGarbage.Proof.Framework.X86_64.Abi
@[expose] public section

/-! # Programs that never load MXCSR return with the caller's -/

open VG VG.X86_64 rind.x86_64.asm

namespace rind.x86_64.mxcsr

/-- A check that this instruction leaves MXCSR alone. -/
def keeps : Ins → Bool
  | .vg i => !loadsMxcsr i
  | .push _ | .pop _ | .aluRsp .. | .leaRsp _ | .lea .. | .leaSym .. | .inc _ | .jmpAlign _
  | .orMem .. | .storeImm .. | .vpcmpeqq .. | .cmpByteZero _ | .shrd32Self .. | .xload ..
  | .movdqaLoad .. | .movdqaStore ..
  | .vmovdqaLoad .. | .vmovdqaStore .. | .align _ | .neg _ | .dec _ | .dec32 _ | .sar ..
  | .cmov .. | .lea32 .. | .notReg _ | .movdMem .. | .imulMem .. | .mulxD32 ..
  | .shift0 .. | .shrd .. | .vmovd .. | .vmovqR .. | .vmovdquLoadD32 .. | .rip (.vmovdqu ..) .. | .imul32 .. | .vzeroall
  | .movSym .. | .mulMem _ | .bt .. => true
  | .pad _ i => !loadsMxcsr i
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
  case vg | pad =>
    simp only [Rind.X86_64.exec, Option.map_eq_some_iff] at h
    obtain ⟨_, e, rfl⟩ := h
    exact exec_mxcsr (by simpa [keeps] using hi) e
  case mulxD32 | vmovqR | vmovdquLoadD32 =>
    simp only [Rind.X86_64.exec, Option.map_eq_some_iff] at h
    obtain ⟨_, e, rfl⟩ := h
    exact exec_mxcsr rfl e
  case cmov =>
    simp only [Rind.X86_64.exec, Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h
    split <;> rfl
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
  case' vmovdqaLoad l _ _ => cases l
  case' vmovdqaStore l _ _ => cases l
  case rip op _ _ =>
    cases op <;> try contradiction
    case vmovdqu l _ =>
      cases l <;>
        (simp only [Rind.X86_64.exec, Option.map_eq_some_iff] at h
         obtain ⟨_, _, rfl⟩ := h; rfl)
  case pop =>
    rw [Rind.X86_64.exec] at h
    split at h <;> [contradiction; skip]
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, _, _, e, rfl⟩ := h
    have m := move e; exact m
  case lea | lea32 | leaSym | notReg | sar =>
    rw [Rind.X86_64.exec] at h
    split at h <;> cases h; rfl
  case align | jmpAlign | shift0 | vmovd | imul32 | vzeroall | inc | neg | dec | dec32 | vpcmpeqq => cases h; rfl
  all_goals
    simp only [Rind.X86_64.exec, guard_some, Option.map_eq_some_iff, State.store64, State.store128, State.store256, Option.some.injEq] at h
    first
    | obtain ⟨_, _, rfl⟩ := h; rfl
    | obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := h; rfl
    | obtain ⟨_, _, ⟨_, rfl⟩, rfl⟩ := h; rfl
    | obtain ⟨_, _, _, rfl⟩ := h; rfl

/-- So do a call and its return. -/
private theorem call_keeps {s s₁ s₂ u : S} (c : I.call s = some s₁) (r : I.ret s₁ s₂ = some u)
    (same : s₂.vg.mxcsr = s₁.vg.mxcsr) : u.vg.mxcsr = s.vg.mxcsr := by
  simp only [Rind.X86_64.call, Option.bind_eq_some_iff, Option.map_eq_some_iff, State.store64, guard_some,
    Option.some.injEq] at c
  obtain ⟨_, e, _, ⟨_, rfl⟩, rfl⟩ := c
  simp only [Rind.X86_64.ret, guard_some] at r
  have m := move e
  exact (move r.2).trans (same.trans m)

/-- A program whose instructions pass the check, its callees' included, returns with the caller's MXCSR. -/
theorem kept {c : Prog I} (hc : c.allInstrs keeps = true) {s u : S} {t : List Leak}
    (e : Exec I c s t u) : u.vg.mxcsr = s.vg.mxcsr := by
  rw [Code.allInstrs_eq, List.all_eq_true] at hc
  exact Exec.keep (M := I) (·.vg.mxcsr) instr_keeps (fun _ h => nomatch h) hc (.inr fun _ _ _ _ => call_keeps) e

end rind.x86_64.mxcsr
