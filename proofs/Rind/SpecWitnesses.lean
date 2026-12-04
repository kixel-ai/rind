import Rind.HypothesisWitness
import Rind.Der.EcdsaSig
import Rind.RistrettoCodec

open Aeneas.Std rind.spec

namespace rind.witness

theorem derToFixed : hypotheses_of% rind.der.der_to_fixed_correct :=
  ⟨(Array.repeat 0#usize 0#u8).to_slice, (Array.repeat 64#usize 0#u8).to_slice,
    32, by decide, by decide, trivial⟩

theorem ristrettoSqrtRatio : hypotheses_of% ristretto255.sqrt_ratio_m1 :=
  ⟨1, 1, trivial⟩

theorem ristrettoMap : hypotheses_of% ristretto255.map_extended :=
  ⟨0, trivial⟩

end rind.witness
