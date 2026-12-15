module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Ssse3.Block
import Rind.HypothesisWitness
@[expose] public section
set_option rind.requireWitness true

open Aeneas Aeneas.Std
namespace Rind.Argon2.Ssse3.witness

private abbrev block := Array.repeat 128#usize 0#u64
private abbrev state := Array.repeat 16#usize 0#u64

theorem blamka : hypotheses_of% Rind.Argon2.Ssse3.blamka_spec :=
  ⟨0#u64, 0#u64, 0#u64, 0#u64, trivial⟩

theorem round : hypotheses_of% Rind.Argon2.Ssse3.round_spec :=
  ⟨Array.repeat 64#usize 0, fun _ => 0#usize, state, fun _ _ => by simp, by intro i hi; interval_cases i <;> rfl, trivial⟩

theorem compress : hypotheses_of% Rind.Argon2.Ssse3.compress_spec :=
  ⟨block, block, none, trivial⟩

end Rind.Argon2.Ssse3.witness

/-- info: Rind.Argon2.Ssse3.witness.blamka witnesses Rind.Argon2.Ssse3.blamka_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.Ssse3.blamka_spec using Rind.Argon2.Ssse3.witness.blamka

/-- info: 'Rind.Argon2.Ssse3.blamka_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.Ssse3.blamka_spec

/-- info: Rind.Argon2.Ssse3.witness.round witnesses Rind.Argon2.Ssse3.round_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.Ssse3.round_spec using Rind.Argon2.Ssse3.witness.round

/-- info: 'Rind.Argon2.Ssse3.round_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.Ssse3.round_spec

/-- info: Rind.Argon2.Ssse3.witness.compress witnesses Rind.Argon2.Ssse3.compress_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.Ssse3.compress_spec using Rind.Argon2.Ssse3.witness.compress

/-- info: 'Rind.Argon2.Ssse3.compress_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.Ssse3.compress_spec
