module
public import Rind.Aarch64.Generated.S2nSha3
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# s2n-bignum's Keccak-f[1600] contracts on aarch64
-/

namespace rind.aarch64

/-! ### Keccak-f[1600]

Each routine permutes the 25-lane states it is given in place, for the round
constants rind passes. -/

/-- `SHA3_KECCAK_F1600_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/sha3_keccak_f1600.ml#L460 -/
theorem sha3_keccak_f1600_spec (a : Std.Array U64 25#usize) (rc : Std.Array U64 24#usize)
    (hrc : rc.val.map (·.bv) = keccakRoundConstants) :
    low.aarch64.sha3_keccak_f1600.sha3_keccak_f1600 a rc ⦃ r =>
      r.val.map (·.bv) = keccak 24 (a.val.map (·.bv)) ⦄ :=
  sha3_keccak_f1600_spec_generated a rc hrc

/-- `SHA3_KECCAK_F1600_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/sha3_keccak_f1600_alt.ml#L245 -/
theorem sha3_keccak_f1600_alt_spec (a : Std.Array U64 25#usize) (rc : Std.Array U64 24#usize)
    (hrc : rc.val.map (·.bv) = keccakRoundConstants) :
    low.aarch64.sha3_keccak_f1600_alt.sha3_keccak_f1600 a rc ⦃ r =>
      r.val.map (·.bv) = keccak 24 (a.val.map (·.bv)) ⦄ :=
  sha3_keccak_f1600_alt_spec_generated a rc hrc

/-- `SHA3_KECCAK2_F1600_SUBROUTINE_CORRECT`, whose two states are consecutive,
as an array of them is,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/sha3_keccak2_f1600.ml#L313 -/
theorem sha3_keccak2_f1600_spec (a : Std.Array (Std.Array U64 25#usize) 2#usize)
    (rc : Std.Array U64 24#usize) (hrc : rc.val.map (·.bv) = keccakRoundConstants) :
    low.aarch64.sha3_keccak2_f1600.sha3_keccak2_f1600 a rc ⦃ r =>
      r.val.map (·.val.map (·.bv)) = (a.val.map (·.val.map (·.bv))).map (keccak 24) ⦄ :=
  WP.spec_mono (sha3_keccak2_f1600_spec_generated a rc hrc) fun r h => by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    have hi2 : i < 2 := by simpa using hi
    simp only [List.getElem_map]
    interval_cases i
    · simpa [getElem!_pos] using h.1
    · simpa [getElem!_pos] using h.2

/-- `SHA3_KECCAK4_F1600_SUBROUTINE_CORRECT`, whose four states are
consecutive, as an array of them is,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/sha3_keccak4_f1600.ml#L1230 -/
theorem sha3_keccak4_f1600_spec (a : Std.Array (Std.Array U64 25#usize) 4#usize)
    (rc : Std.Array U64 24#usize) (hrc : rc.val.map (·.bv) = keccakRoundConstants) :
    low.aarch64.sha3_keccak4_f1600.sha3_keccak4_f1600 a rc ⦃ r =>
      r.val.map (·.val.map (·.bv)) = (a.val.map (·.val.map (·.bv))).map (keccak 24) ⦄ :=
  WP.spec_mono (sha3_keccak4_f1600_spec_generated a rc hrc) fun r h => by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    have hi4 : i < 4 := by simpa using hi
    simp only [List.getElem_map]
    interval_cases i
    · simpa [getElem!_pos] using h.1
    · simpa [getElem!_pos] using h.2.1
    · simpa [getElem!_pos] using h.2.2.1
    · simpa [getElem!_pos] using h.2.2.2

/-- `SHA3_KECCAK4_F1600_ALT_SUBROUTINE_CORRECT`, whose four states are
consecutive, as an array of them is,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/sha3_keccak4_f1600_alt.ml#L1416 -/
theorem sha3_keccak4_f1600_alt_spec (a : Std.Array (Std.Array U64 25#usize) 4#usize)
    (rc : Std.Array U64 24#usize) (hrc : rc.val.map (·.bv) = keccakRoundConstants) :
    low.aarch64.sha3_keccak4_f1600_alt.sha3_keccak4_f1600 a rc ⦃ r =>
      r.val.map (·.val.map (·.bv)) = (a.val.map (·.val.map (·.bv))).map (keccak 24) ⦄ :=
  WP.spec_mono (sha3_keccak4_f1600_alt_spec_generated a rc hrc) fun r h => by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    have hi4 : i < 4 := by simpa using hi
    simp only [List.getElem_map]
    interval_cases i
    · simpa [getElem!_pos] using h.1
    · simpa [getElem!_pos] using h.2.1
    · simpa [getElem!_pos] using h.2.2.1
    · simpa [getElem!_pos] using h.2.2.2

end rind.aarch64
