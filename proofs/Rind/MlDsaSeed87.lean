module
public import Rind.MlDsaSeedWitnesses
import Mathlib.Tactic.IntervalCases
@[expose] public section

open rind.spec rind.spec.mldsa
namespace rind.witness.mlDsa

set_option maxRecDepth 4096 in
set_option maxHeartbeats 9000000 in
theorem key87 : ∃ pk sk, keyGenInternal mlDsa87 minBounds seed = some (pk, sk) := by
  apply keygen
  · intro i hi j hj
    change i < 8 at hi
    change j < 7 at hj
    unfold enoughA expanded G H
    interval_cases i <;> interval_cases j <;> decide +kernel
  · intro i hi
    change i < 15 at hi
    unfold enoughS expanded H
    interval_cases i <;> decide +kernel

end rind.witness.mlDsa
