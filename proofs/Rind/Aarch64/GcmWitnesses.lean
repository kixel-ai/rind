import Rind.HypothesisWitness
import Rind.Aarch64.AesGcm

open Aeneas Aeneas.Std rind.vale
namespace rind.aarch64.witness

theorem gcmCounterBlock : hypotheses_of% counter_block_eq :=
  ⟨0, Array.repeat 12#usize 0#u8, trivial⟩

end rind.aarch64.witness
