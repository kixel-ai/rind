module
public import Rind.VgMlKemSpec
public import Rind.XWing
@[expose] public section

namespace rind.witness.mlKem
open Spec Spec.MLKEM rind.spec rind.spec.mlkem
open scoped Spec.Notations

theorem sliceZeros (n off len : ℕ) (h : off + len ≤ n) :
    slice (Vector.replicate n (0 : Byte)) off len h = Vector.replicate len 0 := by
  apply Vector.ext
  intro i hi
  simp [slice]

-- Three SHAKE128 blocks suffice for each of the nine matrix entries.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem zeroHalts : ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
    Halts (((Vector.replicate 32 (0 : Byte)).append #v[(i : Byte)]).append #v[(j : Byte)]).toList := by
  intro i hi j hj
  interval_cases i <;> interval_cases j <;> exact ⟨168, by decide +kernel⟩

-- X-Wing expands its seed before ML-KEM hashes the first 32 bytes.
-- Rewrite SymCrypt's bit-level sponges to the byte-level SHA-3 spec.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem expandedHalts : ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
    Halts ((G (slice (xwing.expanded (Vector.replicate 32 0)) 0 32 ‖ #v[(3 : Byte)])).1 ‖
      #v[(j : Byte)] ‖ #v[(i : Byte)]).toList := by
  intro i hi j hj
  simp only [G, xwing.expanded, vgMlKem.append_toList, vgMlKem.slice_toList, vgMlKem.sha3_512_vec,
    vgMlKem.shake256_vec]
  interval_cases i <;> interval_cases j <;> exact ⟨168, by decide +kernel⟩

end rind.witness.mlKem
