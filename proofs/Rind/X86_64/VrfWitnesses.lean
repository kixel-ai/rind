module
public import Rind.HypothesisWitness
public import Rind.X86_64.Vrf
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec
namespace rind.x86_64.witness
open rind.x86_64.curves

theorem vrfSplitProof : hypotheses_of% vrf_split_proof :=
  ⟨0#usize, (Array.repeat 0#usize 0#u8).to_slice, trivial⟩

theorem vrfEdwardsResponse : hypotheses_of% vrf_edwards_response :=
  ⟨Array.repeat 32#usize 0#u8, trivial⟩

theorem vrfEdwardsChallenge : hypotheses_of% vrf_edwards_challenge :=
  ⟨(Array.repeat 16#usize 0#u8).to_slice, by simp, trivial⟩

theorem vrfP256Response : hypotheses_of% vrf_p256_response :=
  ⟨Array.repeat 32#usize 0#u8, trivial⟩

end rind.x86_64.witness
