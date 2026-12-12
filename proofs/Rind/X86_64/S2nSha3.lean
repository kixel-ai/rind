module
public import Rind.X86_64.Funs
public import Rind.Keccak
import Rind.X86_64.Generated.S2nSha3
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# s2n-bignum's Keccak-f[1600] contracts on x86_64
-/

namespace rind.x86_64

/-! ### Keccak-f[1600]

Each routine permutes the 25-lane states it is given in place, for the round
constants, and the four-way one's byte-shuffle constants, that rind passes. -/

/-- `SHA3_KECCAK_F1600_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/sha3_keccak_f1600.ml#L736 -/
theorem sha3_keccak_f1600_spec (a : Std.Array U64 25#usize) (rc : Std.Array U64 24#usize)
    (hrc : rc.val.map (·.bv) = keccakRoundConstants) :
    low.x86_64.sha3_keccak_f1600.sha3_keccak_f1600 a rc ⦃ r =>
      r.val.map (·.bv) = keccak 24 (a.val.map (·.bv)) ⦄ :=
  sha3_keccak_f1600_spec_generated a rc hrc

/-- `SHA3_KECCAK4_F1600_ALT_SUBROUTINE_CORRECT`, whose four states are
consecutive, as an array of them is,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/sha3_keccak4_f1600_alt.ml#L1081 -/
theorem sha3_keccak4_f1600_alt_spec (a : Std.Array (Std.Array U64 25#usize) 4#usize)
    (rc : Std.Array U64 24#usize) (rho8 rho56 : Std.Array U64 4#usize)
    (hrc : rc.val.map (·.bv) = keccakRoundConstants) (h8 : rho8.val.map (·.bv) = keccakRho8)
    (h56 : rho56.val.map (·.bv) = keccakRho56) :
    low.x86_64.sha3_keccak4_f1600_alt.sha3_keccak4_f1600 a rc rho8 rho56 ⦃ r =>
      r.val.map (·.val.map (·.bv)) = (a.val.map (·.val.map (·.bv))).map (keccak 24) ⦄ :=
  WP.spec_mono (sha3_keccak4_f1600_spec_generated a rc rho8 rho56
    (by rw [hrc, h8]; decide) (by rw [hrc, h56]; decide) (by rw [h8, h56]; decide)
    hrc h8 h56) fun r h => by
      apply List.ext_getElem (by simp)
      intro i hi hi'
      have hi4 : i < 4 := by simpa using hi
      simp only [List.getElem_map]
      interval_cases i
      · simpa [getElem!_pos] using h.1
      · simpa [getElem!_pos] using h.2.1
      · simpa [getElem!_pos] using h.2.2.1
      · simpa [getElem!_pos] using h.2.2.2

end rind.x86_64
