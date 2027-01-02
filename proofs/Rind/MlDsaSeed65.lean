module
public import Rind.MlDsaSeedWitnesses
import Mathlib.Tactic.IntervalCases
@[expose] public section

open rind.spec rind.spec.mldsa
namespace rind.witness.mlDsa

/-- The bytes key generation expands the zero seed to. -/
def bytes65 : List Byte :=
  [66, 75, 47, 38, 126, 88, 213, 179, 180, 77, 113, 172, 252, 106, 101, 107,
   178, 105, 80, 213, 124, 97, 219, 28, 136, 11, 207, 161, 254, 171, 68, 63,
   205, 13, 174, 225, 147, 130, 67, 20, 202, 248, 238, 64, 99, 127, 27, 223,
   106, 36, 224, 25, 229, 154, 132, 244, 159, 253, 148, 138, 173, 25, 127, 136,
   153, 255, 104, 180, 192, 45, 238, 35, 54, 223, 95, 154, 77, 30, 61, 145,
   90, 253, 16, 69, 137, 117, 255, 1, 217, 219, 248, 188, 188, 117, 181, 225,
   74, 246, 88, 232, 173, 151, 44, 27, 88, 173, 218, 171, 231, 11, 77, 166,
   85, 65, 135, 98, 229, 26, 152, 172, 207, 95, 179, 201, 94, 28, 69, 86]

theorem expanded65 : expanded mlDsa65 seed = bytes65 := by
  rw [expanded, H_128 _ (by decide)]
  decide +kernel

theorem row65_0 : ∀ j < 5, enoughA minBounds mlDsa65 seed 0 j := by
  intro j hj
  unfold enoughA
  rw [expanded65]
  interval_cases j <;> exact enoughG _ (by decide +kernel)

theorem row65_1 : ∀ j < 5, enoughA minBounds mlDsa65 seed 1 j := by
  intro j hj
  unfold enoughA
  rw [expanded65]
  interval_cases j <;> exact enoughG _ (by decide +kernel)

theorem row65_2 : ∀ j < 5, enoughA minBounds mlDsa65 seed 2 j := by
  intro j hj
  unfold enoughA
  rw [expanded65]
  interval_cases j <;> exact enoughG _ (by decide +kernel)

theorem row65_3 : ∀ j < 5, enoughA minBounds mlDsa65 seed 3 j := by
  intro j hj
  unfold enoughA
  rw [expanded65]
  interval_cases j <;> exact enoughG _ (by decide +kernel)

theorem row65_4 : ∀ j < 5, enoughA minBounds mlDsa65 seed 4 j := by
  intro j hj
  unfold enoughA
  rw [expanded65]
  interval_cases j <;> exact enoughG _ (by decide +kernel)

theorem row65_5 : ∀ j < 5, enoughA minBounds mlDsa65 seed 5 j := by
  intro j hj
  unfold enoughA
  rw [expanded65]
  interval_cases j <;> exact enoughG _ (by decide +kernel)

theorem secret65 : ∀ i < 11, enoughS minBounds mlDsa65 seed i := by
  intro i hi
  unfold enoughS
  rw [expanded65]
  interval_cases i <;> exact enoughH 4 9 _ (by decide) (by decide +kernel)

theorem key65 : ∃ pk sk, keyGenInternal mlDsa65 minBounds seed = some (pk, sk) := by
  apply keygen
  · intro i hi
    change i < 6 at hi
    interval_cases i
    · exact row65_0
    · exact row65_1
    · exact row65_2
    · exact row65_3
    · exact row65_4
    · exact row65_5
  · exact secret65

end rind.witness.mlDsa
