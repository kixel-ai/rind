module
public import Rind.MlDsaSeedWitnesses
import Mathlib.Tactic.IntervalCases
@[expose] public section

open rind.spec rind.spec.mldsa
namespace rind.witness.mlDsa

/-- The bytes key generation expands the zero seed to. -/
def bytes44 : List Byte :=
  [186, 113, 249, 246, 78, 17, 186, 235, 88, 250, 156, 111, 187, 110, 20, 230,
   31, 24, 100, 61, 171, 73, 91, 71, 83, 154, 145, 102, 202, 1, 152, 19,
   193, 170, 32, 212, 203, 183, 231, 1, 44, 0, 171, 235, 242, 200, 90, 146,
   4, 163, 161, 171, 89, 111, 206, 39, 231, 130, 60, 182, 9, 243, 123, 41,
   121, 49, 17, 90, 218, 43, 116, 132, 183, 82, 123, 187, 209, 94, 114, 42,
   167, 211, 91, 196, 227, 239, 176, 190, 61, 2, 185, 6, 237, 210, 23, 107,
   197, 193, 97, 10, 64, 119, 79, 14, 186, 51, 52, 248, 181, 190, 86, 232,
   120, 113, 179, 195, 167, 114, 192, 114, 15, 163, 118, 102, 174, 23, 53, 253]

theorem expanded44 : expanded mlDsa44 seed = bytes44 := by
  rw [expanded, H_128 _ (by decide)]
  decide +kernel

theorem row44_0 : ∀ j < 4, enoughA minBounds mlDsa44 seed 0 j := by
  intro j hj
  unfold enoughA
  rw [expanded44]
  interval_cases j <;> exact enoughG _ (by decide +kernel)

theorem row44_1 : ∀ j < 4, enoughA minBounds mlDsa44 seed 1 j := by
  intro j hj
  unfold enoughA
  rw [expanded44]
  interval_cases j <;> exact enoughG _ (by decide +kernel)

theorem row44_2 : ∀ j < 4, enoughA minBounds mlDsa44 seed 2 j := by
  intro j hj
  unfold enoughA
  rw [expanded44]
  interval_cases j <;> exact enoughG _ (by decide +kernel)

theorem row44_3 : ∀ j < 4, enoughA minBounds mlDsa44 seed 3 j := by
  intro j hj
  unfold enoughA
  rw [expanded44]
  interval_cases j <;> exact enoughG _ (by decide +kernel)

theorem secret44 : ∀ i < 8, enoughS minBounds mlDsa44 seed i := by
  intro i hi
  unfold enoughS
  rw [expanded44]
  interval_cases i <;> exact enoughH 2 15 _ (by decide) (by decide +kernel)

theorem key44 : ∃ pk sk, keyGenInternal mlDsa44 minBounds seed = some (pk, sk) := by
  apply keygen
  · intro i hi
    change i < 4 at hi
    interval_cases i
    · exact row44_0
    · exact row44_1
    · exact row44_2
    · exact row44_3
  · exact secret44

end rind.witness.mlDsa
