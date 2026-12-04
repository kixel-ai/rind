import Rind.X86_64.Funs
import Rind.Core
open Aeneas Aeneas.Std Result

namespace rind.x86_64

/-- RFC 9381 §5.4.4's byte framing. The decoder accepts exactly `ptLen +
cLen + qLen` bytes and returns `Gamma`, `c`, and `s` in wire order. Both
suites use `cLen = 16` and `qLen = 32`. Point and scalar validation follow
this split in the caller. -/
theorem vrf_split_proof (pointLen : Usize) (proof : Slice U8) :
    high.vrf.split_proof pointLen proof ⦃ parts =>
      if proof.length = pointLen.val + 16 + 32 then
        ∃ gamma challenge response, parts = some (gamma, challenge, response) ∧
          gamma.val ++ challenge.val ++ response.val = proof.val
      else parts = none ⦄ := by
  have responseLen (response : Slice U8) : response.len = 32#usize ↔ response.val.length = 32 := by
    constructor
    · intro h
      simpa [Slice.length] using congrArg UScalar.val h
    · intro h
      apply UScalar.eq_of_val_eq
      simpa [Slice.length] using h
  by_cases hgamma : pointLen.val ≤ proof.val.length
  · by_cases hchallenge : 16 ≤ proof.val.length - pointLen.val
    · have hresponse : proof.val.length - pointLen.val - 16 = 32 ↔
          proof.val.length = pointLen.val + 16 + 32 := by omega
      by_cases hlen : proof.val.length = pointLen.val + 16 + 32
      all_goals
        first | have htail := hresponse.mpr hlen | have htail := mt hresponse.mp hlen
        simp only [Slice.length, hlen, ite_true, ite_false]
        simp [high.vrf.split_proof, core.slice.Slice.split_first_chunk, Slice.length,
          core.option.Option.Insts.CoreOpsTry_traitTry.branch,
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
          core.result.Result.ok, core.array.TryFromSharedArraySlice.try_from,
          hgamma, hchallenge, responseLen, htail, List.append_assoc, -List.drop_drop]
    · have hlen : proof.val.length ≠ pointLen.val + 16 + 32 := by omega
      simp [high.vrf.split_proof, core.slice.Slice.split_first_chunk, Slice.length,
        core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
        hgamma, hchallenge, hlen]
  · have hlen : proof.val.length ≠ pointLen.val + 16 + 32 := by omega
    simp [high.vrf.split_proof, core.slice.Slice.split_first_chunk, Slice.length,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, hgamma, hlen]

end rind.x86_64
