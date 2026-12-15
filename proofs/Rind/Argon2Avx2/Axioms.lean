module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Avx2.Block
import Rind.HypothesisWitness
@[expose] public section
set_option rind.requireWitness true

open Aeneas Aeneas.Std
namespace Rind.Argon2.Avx2.witness

private abbrev block := Array.repeat 128#usize 0#u64

theorem avx2_fbla : hypotheses_of% Rind.Argon2.avx2_fbla_spec :=
  ⟨0, 0, trivial⟩

theorem rows : hypotheses_of% Rind.Argon2.Avx2.rows_spec :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, trivial⟩

theorem avx2_gb : hypotheses_of% Rind.Argon2.avx2_gb_spec :=
  ⟨0, 0, 0, 0, trivial⟩

theorem runRows : hypotheses_of% Rind.Argon2.Avx2.runRows_spec :=
  ⟨Array.repeat 16#usize 0#u64, Array.repeat 16#usize 0#u64, trivial⟩

theorem compress : hypotheses_of% Rind.Argon2.Avx2.compress_spec :=
  ⟨block, block, none, trivial⟩

end Rind.Argon2.Avx2.witness

/-- info: Rind.Argon2.Avx2.witness.avx2_fbla witnesses Rind.Argon2.avx2_fbla_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.avx2_fbla_spec using Rind.Argon2.Avx2.witness.avx2_fbla

/-- info: 'Rind.Argon2.avx2_fbla_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.avx2_fbla_spec

/-- info: Rind.Argon2.Avx2.witness.rows witnesses Rind.Argon2.Avx2.rows_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.Avx2.rows_spec using Rind.Argon2.Avx2.witness.rows

/-- info: 'Rind.Argon2.Avx2.rows_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.Avx2.rows_spec

/-- info: Rind.Argon2.Avx2.witness.rows witnesses Rind.Argon2.Avx2.columns_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.Avx2.columns_spec using Rind.Argon2.Avx2.witness.rows

/-- info: 'Rind.Argon2.Avx2.columns_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.Avx2.columns_spec

/-- info: Rind.Argon2.Avx2.witness.avx2_gb witnesses Rind.Argon2.avx2_gb_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.avx2_gb_spec using Rind.Argon2.Avx2.witness.avx2_gb

/-- info: 'Rind.Argon2.avx2_gb_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.avx2_gb_spec

/-- info: Rind.Argon2.Avx2.witness.runRows witnesses Rind.Argon2.Avx2.runRows_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.Avx2.runRows_spec using Rind.Argon2.Avx2.witness.runRows

/-- info: 'Rind.Argon2.Avx2.runRows_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.Avx2.runRows_spec

/-- info: Rind.Argon2.Avx2.witness.runRows witnesses Rind.Argon2.Avx2.runColumns_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.Avx2.runColumns_spec using Rind.Argon2.Avx2.witness.runRows

/-- info: 'Rind.Argon2.Avx2.runColumns_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.Avx2.runColumns_spec

/-- info: Rind.Argon2.Avx2.witness.compress witnesses Rind.Argon2.Avx2.compress_spec; outside facts: [] -/
#guard_msgs in
#check_witness Rind.Argon2.Avx2.compress_spec using Rind.Argon2.Avx2.witness.compress

/-- info: 'Rind.Argon2.Avx2.compress_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.Avx2.compress_spec
