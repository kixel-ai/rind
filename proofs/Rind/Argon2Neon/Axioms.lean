module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Neon.Block
import Rind.HypothesisWitness
@[expose] public section
set_option rind.requireWitness true

open Aeneas Aeneas.Std
namespace Rind.Argon2.Neon.witness

private abbrev block := Array.repeat 128#usize 0#u64
private abbrev state := Array.repeat 16#usize 0#u64

theorem umull : hypotheses_of% Rind.Argon2.Neon.umull_spec :=
  ⟨0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, trivial⟩

theorem rider : hypotheses_of% Rind.Argon2.Neon.rider_spec :=
  ⟨state, trivial⟩

theorem round : hypotheses_of% Rind.Argon2.Neon.round_spec :=
  ⟨.neon, state, state, trivial⟩

theorem compress : hypotheses_of% Rind.Argon2.Neon.compress_spec :=
  ⟨.neon, block, block, none, trivial⟩

end Rind.Argon2.Neon.witness

/-- info: Rind.Argon2.Neon.witness.umull witnesses Rind.Argon2.Neon.umull_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.Neon.umull_spec using Rind.Argon2.Neon.witness.umull

/-- info: 'Rind.Argon2.Neon.umull_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.Neon.umull_spec

/-- info: Rind.Argon2.Neon.witness.umull witnesses Rind.Argon2.Neon.umlal_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.Neon.umlal_spec using Rind.Argon2.Neon.witness.umull

/-- info: 'Rind.Argon2.Neon.umlal_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.Neon.umlal_spec

/-- info: Rind.Argon2.Neon.witness.rider witnesses Rind.Argon2.Neon.rider_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.Neon.rider_spec using Rind.Argon2.Neon.witness.rider

/-- info: 'Rind.Argon2.Neon.rider_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.Neon.rider_spec

/-- info: Rind.Argon2.Neon.witness.round witnesses Rind.Argon2.Neon.round_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.Neon.round_spec using Rind.Argon2.Neon.witness.round

/-- info: 'Rind.Argon2.Neon.round_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.Neon.round_spec

/-- info: Rind.Argon2.Neon.witness.compress witnesses Rind.Argon2.Neon.compress_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.Neon.compress_spec using Rind.Argon2.Neon.witness.compress

/-- info: 'Rind.Argon2.Neon.compress_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.Neon.compress_spec
