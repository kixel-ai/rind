module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Neon.Block
@[expose] public section

/-- info: 'Rind.Argon2.Neon.umull_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.Neon.umull_spec

/-- info: 'Rind.Argon2.Neon.umlal_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.Neon.umlal_spec

/-- info: 'Rind.Argon2.Neon.rider_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.Neon.rider_spec

/-- info: 'Rind.Argon2.Neon.round_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.Neon.round_spec

/-- info: 'Rind.Argon2.Neon.compress_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rind.Argon2.Neon.compress_spec
