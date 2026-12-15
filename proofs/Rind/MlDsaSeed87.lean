module
public import Rind.MlDsaSeedWitnesses
@[expose] public section

open VG.Spec.MlDsa rind.spec rind.spec.mldsa
namespace rind.witness.mlDsa

set_option maxRecDepth 4096 in
set_option maxHeartbeats 9000000 in
theorem key87 : ∃ pk sk, keyGenInternal mlDsa87 minBounds seed = some (pk, sk) := by
  apply keygen
  · intro i hi j hj
    change i < 8 at hi
    change j < 7 at hj
    unfold enoughA expanded G H
    rw [vgSha3.shake128_eq_vg, vgSha3.shake256_eq_vg]
    interval_cases i <;> interval_cases j <;> decide +kernel
  · intro i hi
    change i < 15 at hi
    unfold enoughS expanded H
    rw [vgSha3.shake256_eq_vg, vgSha3.shake256_eq_vg]
    interval_cases i <;> decide +kernel

end rind.witness.mlDsa
