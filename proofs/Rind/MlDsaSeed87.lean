module
public import Rind.MlDsaSeedWitnesses
import Mathlib.Tactic.IntervalCases
@[expose] public section

open rind.spec rind.spec.mldsa
namespace rind.witness.mlDsa

/-- The bytes key generation expands the zero seed to. -/
def bytes87 : List Byte :=
  [228, 95, 252, 140, 199, 61, 184, 133, 220, 102, 46, 98, 161, 140, 216, 227,
   128, 50, 151, 17, 127, 165, 101, 136, 20, 169, 133, 181, 255, 29, 183, 180,
   28, 200, 196, 0, 223, 27, 83, 21, 66, 213, 204, 237, 165, 193, 139, 93,
   160, 210, 207, 127, 175, 6, 245, 169, 197, 66, 82, 61, 50, 85, 149, 235,
   47, 46, 197, 202, 245, 129, 38, 123, 76, 240, 0, 127, 94, 191, 220, 38,
   112, 217, 133, 32, 188, 253, 236, 75, 157, 191, 64, 33, 143, 49, 174, 252,
   139, 75, 29, 147, 176, 211, 49, 71, 79, 250, 183, 153, 214, 90, 137, 47,
   221, 71, 186, 202, 220, 150, 35, 35, 163, 47, 184, 186, 21, 73, 209, 97]

theorem expanded87 : expanded mlDsa87 seed = bytes87 := by
  rw [expanded, H_128 _ (by decide)]
  decide +kernel

theorem row87_0 : ∀ j < 7, enoughA minBounds mlDsa87 seed 0 j := by
  intro j hj
  unfold enoughA
  rw [expanded87]
  interval_cases j <;> exact enoughG _ (by decide +kernel)

theorem row87_1 : ∀ j < 7, enoughA minBounds mlDsa87 seed 1 j := by
  intro j hj
  unfold enoughA
  rw [expanded87]
  interval_cases j <;> exact enoughG _ (by decide +kernel)

theorem row87_2 : ∀ j < 7, enoughA minBounds mlDsa87 seed 2 j := by
  intro j hj
  unfold enoughA
  rw [expanded87]
  interval_cases j <;> exact enoughG _ (by decide +kernel)

theorem row87_3 : ∀ j < 7, enoughA minBounds mlDsa87 seed 3 j := by
  intro j hj
  unfold enoughA
  rw [expanded87]
  interval_cases j <;> exact enoughG _ (by decide +kernel)

theorem row87_4 : ∀ j < 7, enoughA minBounds mlDsa87 seed 4 j := by
  intro j hj
  unfold enoughA
  rw [expanded87]
  interval_cases j <;> exact enoughG _ (by decide +kernel)

theorem row87_5 : ∀ j < 7, enoughA minBounds mlDsa87 seed 5 j := by
  intro j hj
  unfold enoughA
  rw [expanded87]
  interval_cases j <;> exact enoughG _ (by decide +kernel)

theorem row87_6 : ∀ j < 7, enoughA minBounds mlDsa87 seed 6 j := by
  intro j hj
  unfold enoughA
  rw [expanded87]
  interval_cases j <;> exact enoughG _ (by decide +kernel)

theorem row87_7 : ∀ j < 7, enoughA minBounds mlDsa87 seed 7 j := by
  intro j hj
  unfold enoughA
  rw [expanded87]
  interval_cases j <;> exact enoughG _ (by decide +kernel)

theorem secret87 : ∀ i < 15, enoughS minBounds mlDsa87 seed i := by
  intro i hi
  unfold enoughS
  rw [expanded87]
  interval_cases i <;> exact enoughH 2 15 _ (by decide) (by decide +kernel)

theorem key87 : ∃ pk sk, keyGenInternal mlDsa87 minBounds seed = some (pk, sk) := by
  apply keygen
  · intro i hi
    change i < 8 at hi
    interval_cases i
    · exact row87_0
    · exact row87_1
    · exact row87_2
    · exact row87_3
    · exact row87_4
    · exact row87_5
    · exact row87_6
    · exact row87_7
  · exact secret87

end rind.witness.mlDsa
