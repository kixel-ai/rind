module
import Mathlib.Tactic.CasesM
public import Rind.Aarch64.Sail
public import RindIsa.AArch64.Vpaes

@[expose] public section
namespace ArmPilot.Routine
open VG Rind.AArch64

/-- Forms in the two single-block VPAES paths. Only the load/store
instructions need a memory permission proof to execute. -/
def ordinary : Instr → Bool
  | .stpFrame | .movFp | .restoreFrame16 | .movReg .. | .moviB .. | .andImm .. | .eorImm ..
  | .ld1 1 .. | .ld1 2 .. | .ld1 4 .. | .st1 1 ..
  | .vg (.addImm ..) | .vg (.subImm ..) | .vg (.add ..) | .vg (.lsl ..) | .vg (.ldr .w ..)
  | .vg (.vop (.logic ..)) | .vg (.vop (.tbl ..)) | .vg (.vop (.ext ..))
  | .vg (.vop (.shift .ushr .b16 ..)) => true
  | _ => false

def supportedWord (i : Instr) : Bool :=
  match i with
  | .adrOffset .. => true
  | .vg j => ordinary i && covered j && decide (Legal j)
  | _ => ordinary i && rindCovered i && decide (RindLegal i)

private theorem stableWord (i : Instr) (h : ordinary i) :
    (∀ a, Ready i a) ∧ Stable i ∧ (∃ n, ∀ s, (addrs i s).length = n) := by
  unfold ordinary at h
  split at h <;> try contradiction
  all_goals
    refine ⟨fun _ => trivial, ?_, ?_⟩
    · intro s b ok
      simp only [exec, AArch64.exec, AArch64.addr, AArch64.VOp.eval, ldVecs, stVecs,
        AArch64.State.load, AArch64.State.store, Option.map_some,
        Option.ite_none_right_eq_some, Option.some.injEq, Option.map_eq_some_iff,
        Option.bind_eq_some_iff] at ok
      try casesm* _ ∧ _, ∃ _, _
      subst_vars
      try cases_type Bool
      all_goals refine ⟨rfl, fun u => ⟨?_, rfl⟩⟩
      all_goals simp_all only [exec, feed, AArch64.exec, AArch64.addr, AArch64.VOp.eval, ldVecs, stVecs,
        AArch64.State.load, AArch64.State.store, Option.bind_some, Option.map_some, AArch64.State.setV, and_self,
        ↓reduceIte]
      all_goals rfl
    · simp [addrs, AArch64.addrs]; exact ⟨_, fun _ => rfl⟩

theorem supported {is : List Instr} (h : is.all supportedWord) : Supported is := by
  intro i hi enc
  have ok := List.all_eq_true.mp h i hi
  unfold supportedWord at ok
  split at ok
  · exact False.elim (enc rfl)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ⟨(pilot _ ok.1.2 ok.2).2, stableWord _ ok.1.1⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ⟨rindPilot _ ok.1.2 ok.2, stableWord _ ok.1.1⟩

end ArmPilot.Routine
