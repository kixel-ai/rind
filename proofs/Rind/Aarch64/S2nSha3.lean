module
public import Rind.Aarch64.Funs
public import Rind.Keccak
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
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/sha3_keccak_f1600.ml#L460 -/
axiom sha3_keccak_f1600_spec (a : Std.Array U64 25#usize) (rc : Std.Array U64 24#usize)
    (hrc : rc.val.map (·.bv) = keccakRoundConstants) :
    low.aarch64.sha3_keccak_f1600.sha3_keccak_f1600 a rc ⦃ r =>
      r.val.map (·.bv) = keccak 24 (a.val.map (·.bv)) ⦄

/-- `SHA3_KECCAK_F1600_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/sha3_keccak_f1600_alt.ml#L245 -/
axiom sha3_keccak_f1600_alt_spec (a : Std.Array U64 25#usize) (rc : Std.Array U64 24#usize)
    (hrc : rc.val.map (·.bv) = keccakRoundConstants) :
    low.aarch64.sha3_keccak_f1600_alt.sha3_keccak_f1600 a rc ⦃ r =>
      r.val.map (·.bv) = keccak 24 (a.val.map (·.bv)) ⦄

/-- `SHA3_KECCAK2_F1600_SUBROUTINE_CORRECT`, whose two states are consecutive,
as an array of them is,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/sha3_keccak2_f1600.ml#L313 -/
axiom sha3_keccak2_f1600_spec (a : Std.Array (Std.Array U64 25#usize) 2#usize)
    (rc : Std.Array U64 24#usize) (hrc : rc.val.map (·.bv) = keccakRoundConstants) :
    low.aarch64.sha3_keccak2_f1600.sha3_keccak2_f1600 a rc ⦃ r =>
      r.val.map (·.val.map (·.bv)) = (a.val.map (·.val.map (·.bv))).map (keccak 24) ⦄

/-- `SHA3_KECCAK4_F1600_SUBROUTINE_CORRECT`, whose four states are
consecutive, as an array of them is,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/sha3_keccak4_f1600.ml#L1230 -/
axiom sha3_keccak4_f1600_spec (a : Std.Array (Std.Array U64 25#usize) 4#usize)
    (rc : Std.Array U64 24#usize) (hrc : rc.val.map (·.bv) = keccakRoundConstants) :
    low.aarch64.sha3_keccak4_f1600.sha3_keccak4_f1600 a rc ⦃ r =>
      r.val.map (·.val.map (·.bv)) = (a.val.map (·.val.map (·.bv))).map (keccak 24) ⦄

/-- `SHA3_KECCAK4_F1600_ALT_SUBROUTINE_CORRECT`, whose four states are
consecutive, as an array of them is,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/sha3_keccak4_f1600_alt.ml#L1416 -/
axiom sha3_keccak4_f1600_alt_spec (a : Std.Array (Std.Array U64 25#usize) 4#usize)
    (rc : Std.Array U64 24#usize) (hrc : rc.val.map (·.bv) = keccakRoundConstants) :
    low.aarch64.sha3_keccak4_f1600_alt.sha3_keccak4_f1600 a rc ⦃ r =>
      r.val.map (·.val.map (·.bv)) = (a.val.map (·.val.map (·.bv))).map (keccak 24) ⦄

end rind.aarch64
