module
public import Rind.HypothesisWitness
public import Rind.Der.EcdsaSig
public import Rind.RistrettoCodec
@[expose] public section

open Aeneas.Std rind.spec

namespace rind.witness

theorem derToFixed : hypotheses_of% rind.der.der_to_fixed_correct :=
  ⟨(Array.repeat 0#usize 0#u8).to_slice, (Array.repeat 64#usize 0#u8).to_slice,
    32, by decide, by decide, trivial⟩

open curve25519 in
theorem ristrettoDecode : hypotheses_of% ristretto255.decode_with_invsqrt := by
  let v : ZMod p := -d - 1
  exact ⟨Unit, fun _ _ => (), 0, (sqrtRatioM1 1 v).2, by simp [v], trivial⟩

open curve25519 in
theorem ristrettoEncode : hypotheses_of% ristretto255.encode_even := by
  let P : edwards.Point := 0
  have even : Even P := ⟨0, by simp [P]⟩
  exact ⟨P, even, 1, (sqrtRatioM1 1 0).2, one_ne_zero, by simp [P], trivial⟩

theorem ristrettoSqrtRatio : hypotheses_of% ristretto255.sqrt_ratio_m1 :=
  ⟨1, 1, trivial⟩

theorem ristrettoMap : hypotheses_of% ristretto255.map_extended :=
  ⟨0, trivial⟩

end rind.witness
