module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.HypothesisWitness
public import Rind.Aarch64.Ed448Keys
@[expose] public section

open Aeneas Aeneas.Std Result
namespace rind.aarch64.curve448.witness
open Points

private abbrev zero := Array.repeat 8#usize 0#u64
private abbrev bytes := Array.repeat 57#usize 0#u8

theorem fromSeed : hypotheses_of% SigningKey.from_seed_spec := ⟨bytes, trivial⟩

theorem wrongLength : hypotheses_of% ed448_verify_wrong_length :=
  ⟨⟨bytes, ⟨zero, zero, zero, zero⟩⟩, bytes.to_slice, bytes.to_slice, by decide, trivial⟩

theorem fromBytes : hypotheses_of% VerifyingKey.from_bytes_spec := ⟨bytes.to_slice, trivial⟩

theorem sign : hypotheses_of% SigningKey.sign_spec := by
  obtain ⟨sk, hs⟩ := WP.spec_exists (SigningKey.from_seed_spec bytes)
  exact ⟨sk, bytes, hs, bytes.to_slice, trivial⟩

theorem verify : hypotheses_of% VerifyingKey.verify_spec := by
  obtain ⟨e, he⟩ := WP.spec_exists extRepr_IDENTITY
  obtain ⟨p, hp⟩ := WP.spec_exists (ExtensiblePoint.to_twisted_spec e 0 he)
  exact ⟨{ point := p, bytes }, 0, hp, Array.repeat 114#usize 0#u8, bytes.to_slice, trivial⟩

end rind.aarch64.curve448.witness
