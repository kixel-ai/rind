module
public import Rind.Armv7.Nist.Order
public import Rind.Armv7.Nist.Sub
public import Rind.Armv7.Nist.Wide
@[expose] public section
open rind.armv7.nist

/-! The carry, borrow and dispatch proofs use only Lean's standard axioms.
The field operations additionally use the specified fiat-crypto contracts. -/

/-- info: 'rind.armv7.nist.order_n256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms order_n256

/-- info: 'rind.armv7.nist.modinv_n256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms modinv_n256

/-- info: 'rind.armv7.nist.mul_add_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mul_add_spec

/-- info: 'rind.armv7.nist.mul_wide_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mul_wide_spec

/-- info: 'rind.armv7.nist.add_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms add_spec

/-- info: 'rind.armv7.nist.sub_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sub_spec

/-- info: 'rind.armv7.nist.reduce_spec' depends on axioms: [propext, Classical.choice, Quot.sound, fiat_p256_selectznz_spec] -/
#guard_msgs in
#print axioms reduce_spec

/-- info: 'rind.armv7.nist.subtract_if_above_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_selectznz_spec] -/
#guard_msgs in
#print axioms subtract_if_above_spec

/-- info: 'rind.armv7.nist.nonzero_spec' depends on axioms: [propext, Classical.choice, Quot.sound, fiat_p256_nonzero_spec] -/
#guard_msgs in
#print axioms nonzero_spec
