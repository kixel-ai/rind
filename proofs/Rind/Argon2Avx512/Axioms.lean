module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Avx512.Block
import Rind.HypothesisWitness
@[expose] public section
set_option rind.requireWitness true

open Aeneas Aeneas.Std
namespace Rind.Argon2.Avx512.witness

private abbrev block := Array.repeat 128#usize 0#u64
private abbrev state := Array.repeat 16#usize 0#u64

theorem muladd : hypotheses_of% Rind.Argon2.Avx512.muladd_spec :=
  ⟨0, 0, trivial⟩

theorem round : hypotheses_of% Rind.Argon2.Avx512.round_spec :=
  ⟨state, state, state, state, trivial⟩

theorem row_rounds : hypotheses_of% Rind.Argon2.Avx512.row_rounds :=
  ⟨state, state, state, state, state, state, state, state, trivial⟩

theorem compress : hypotheses_of% Rind.Argon2.Avx512.compress_spec :=
  ⟨block, block, none, trivial⟩

end Rind.Argon2.Avx512.witness

/-- info: Rind.Argon2.Avx512.witness.muladd witnesses Rind.Argon2.Avx512.muladd_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.Avx512.muladd_spec using Rind.Argon2.Avx512.witness.muladd

/-- info: 'Rind.Argon2.Avx512.muladd_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.Avx512.muladd_spec

/-- info: Rind.Argon2.Avx512.witness.round witnesses Rind.Argon2.Avx512.round_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.Avx512.round_spec using Rind.Argon2.Avx512.witness.round

/-- info: 'Rind.Argon2.Avx512.round_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.Avx512.round_spec

/-- info: Rind.Argon2.Avx512.witness.row_rounds witnesses Rind.Argon2.Avx512.row_rounds; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.Avx512.row_rounds using Rind.Argon2.Avx512.witness.row_rounds

/-- info: 'Rind.Argon2.Avx512.row_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.Avx512.row_rounds

/-- info: Rind.Argon2.Avx512.witness.row_rounds witnesses Rind.Argon2.Avx512.column_rounds; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.Avx512.column_rounds using Rind.Argon2.Avx512.witness.row_rounds

/-- info: 'Rind.Argon2.Avx512.column_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.Avx512.column_rounds

/-- info: Rind.Argon2.Avx512.witness.compress witnesses Rind.Argon2.Avx512.compress_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.Avx512.compress_spec using Rind.Argon2.Avx512.witness.compress

/-- info: 'Rind.Argon2.Avx512.compress_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.Avx512.compress_spec
