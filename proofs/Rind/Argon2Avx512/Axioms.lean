module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Avx512.Block
@[expose] public section

/-- info: 'Rind.Argon2.Avx512.muladd_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.Avx512.muladd_spec

/-- info: 'Rind.Argon2.Avx512.round_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.Avx512.round_spec

/-- info: 'Rind.Argon2.Avx512.row_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.Avx512.row_rounds

/-- info: 'Rind.Argon2.Avx512.column_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.Avx512.column_rounds

/-- info: 'Rind.Argon2.Avx512.compress_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.Avx512.compress_spec
