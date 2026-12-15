module
public import Rind.MlDsaSeedWitnesses
@[expose] public section

open VG.Spec.MlDsa rind.spec rind.spec.mldsa
namespace rind.witness.mlDsa

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem key44 : ∃ pk sk, keyGenInternal mlDsa44 minBounds seed = some (pk, sk) := by
  apply keygen
  · intro i hi j hj
    change i < 4 at hi
    change j < 4 at hj
    unfold enoughA expanded G H
    rw [vgSha3.shake128_eq_vg, vgSha3.shake256_eq_vg]
    interval_cases i <;> interval_cases j <;> decide +kernel
  · intro i hi
    change i < 8 at hi
    unfold enoughS expanded H
    rw [vgSha3.shake256_eq_vg, vgSha3.shake256_eq_vg]
    interval_cases i <;> decide +kernel

end rind.witness.mlDsa
