module
public import Rind.Armv7.Nist.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

namespace rind.armv7.nist

theorem next_i32_spec (r : core.ops.range.Range I32) :
    core.iter.range.IteratorRange.next core.iter.range.StepI32 r ⦃ (o : Option I32) (r' : core.ops.range.Range I32) =>
      (if r.start.val < r.end.val then o = some r.start ∧ r'.start.val = r.start.val + 1
       else o = none ∧ r'.start = r.start) ∧ r'.end = r.end ⦄ := by
  unfold core.iter.range.IteratorRange.next
  simp only [core.iter.range.StepI32, core.iter.range.IScalarStep]
  simp [liftFun2, liftFun1, core.cmp.impls.PartialOrdI32.lt, core.clone.impls.CloneI32.clone,
    core.iter.range.IScalarStep.forward_checked]
  by_cases h : r.start.val < r.end.val
  · have hm : r.start.val + 1 ≤ I32.max := by scalar_tac
    simp only [h, hm, ↓reduceIte, ↓reduceDIte, bind_ok, WP.spec_ok]
    simp [IScalar.ofInt_val_eq]
  · simp only [h, ↓reduceIte, WP.spec_ok]; simp

theorem rev_i32 (r : core.iter.adapters.rev.Rev (core.ops.range.Range I32)) (hs : r.iter.start.val = 0) :
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepI32) r ⦃ o r' =>
      r'.iter.start = r.iter.start ∧
        (if 0 < r.iter.end.val then o = some r'.iter.end ∧ r'.iter.end.val + 1 = r.iter.end.val
          else o = none) ⦄ := by
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
  simp only [core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back,
    core.iter.range.StepI32, core.iter.range.IScalarStep, core.iter.range.IScalarStep.backward_checked]
  by_cases h : 0 < r.iter.end.val
  · have h1 : 1 ≤ r.iter.end.val := by omega
    simp [liftFun2, core.cmp.impls.PartialOrdI32.lt, hs, h, h1]
  · simp [liftFun2, core.cmp.impls.PartialOrdI32.lt, hs, h]

end rind.armv7.nist
