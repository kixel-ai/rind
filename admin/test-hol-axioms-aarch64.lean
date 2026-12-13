import Rind.Aarch64.Generated.S2nSha3
open Aeneas Aeneas.Std rind.spec

namespace rind.aarch64

-- The permutation applies only with the specified round constants.
example (a : Std.Array U64 25#usize) (rc : Std.Array U64 24#usize)
    (hrc : rc.val.map (·.bv) = keccakRoundConstants) :
    low.aarch64.sha3_keccak_f1600.sha3_keccak_f1600 a rc ⦃ r =>
      r.val.map (·.bv) = keccak 24 (a.val.map (·.bv)) ⦄ :=
  sha3_keccak_f1600_spec_generated a rc hrc

set_option linter.unusedVariables false in
example (a : Std.Array U64 25#usize) (rc : Std.Array U64 24#usize) : True := by
  fail_if_success
    have : low.aarch64.sha3_keccak_f1600.sha3_keccak_f1600 a rc ⦃ r =>
        r.val.map (·.bv) = keccak 24 (a.val.map (·.bv)) ⦄ := by
      apply sha3_keccak_f1600_spec_generated
      assumption
  trivial

end rind.aarch64
