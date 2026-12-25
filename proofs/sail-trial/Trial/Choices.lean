module
public import Trial.Settings
@[expose] public section

/-! Two of the 325 choices Arm leaves to whoever builds the CPU. Any will do. -/

namespace Trial
open Armv9 Armv9.Functions Register
set_option autoImplicit true
variable [Hooks] {v : Values}

theorem Reads.ite {c : Prop} [Decidable c] {p q : Armv9.SailM α} (h : Reads v p P) (h' : Reads v q P) : Reads v (if c then p else q) P := by split <;> assumption
theorem Reads.hit {c : Prop} [Decidable c] {p q : Armv9.SailM α} (yes : c) (h : Reads v p P) : Reads v (if c then p else q) P := by rwa [ite_eq_left yes]
/-- Find the choice `s` in Arm's list. -/
scoped macro "choice " s:str : tactic => `(tactic| (
  generalize e : $s = x
  have yes := beq_iff_eq.mpr e.symm
  unfold ImpDefBool
  repeat' (first
    | with_reducible exact Reads.pure trivial
    | with_reducible exact (Reads.reg _).mono fun _ _ => trivial
    | (unfold HaveStatisticalProfilingv1p2; with_reducible exact (feature _).mono fun _ _ => trivial)
    | with_reducible refine Reads.hit yes ?_
    | with_reducible refine Reads.ite ?_ ?_
    | with_reducible refine Reads.bind (Reads.reg _) fun _ _ => ?_)))
set_option maxRecDepth 4000 in
theorem impDef : Reads v (ImpDefBool "EL3 trap priority when SDD == '1'") fun _ => True := by choice "EL3 trap priority when SDD == '1'"
set_option maxRecDepth 4000 in
theorem impDefTags : Reads v (ImpDefBool "No tag checking of SIMD&FP loads and stores in Streaming SVE mode") fun _ => True := by
  choice "No tag checking of SIMD&FP loads and stores in Streaming SVE mode"

end Trial
