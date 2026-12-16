module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.HypothesisWitness
public import Rind.Aarch64.Poly1305Unbounded
@[expose] public section

open Aeneas Aeneas.Std Result
namespace rind.aarch64.witness

/-- Two pieces, so the list is not vacuous. -/
theorem polyUnbounded : hypotheses_of% poly_unbounded.unbounded_spec :=
  ⟨Array.repeat 32#usize 0#u8,
    [(Array.repeat 1024#usize 0#u8).to_slice, (Array.repeat 1#usize 0#u8).to_slice], trivial⟩

end rind.aarch64.witness
