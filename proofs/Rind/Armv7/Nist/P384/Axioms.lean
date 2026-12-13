module
public import Rind.Armv7.Nist.P384.OrderOps
public import Rind.Armv7.Nist.P384.Coordinates
public import Rind.Armv7.Nist.P384.Row
public import Rind.Armv7.Sha512Hash
@[expose] public section
open rind.armv7.nist.P384

/-! Pin the dependencies of the ARMv7 P-384 arithmetic and SHA-384. -/

/-- info: 'rind.armv7.nist.P384.order_n384' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms order_n384

/-- info: 'rind.armv7.nist.P384.modinv_n384' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms modinv_n384

/-- info: 'rind.armv7.nist.P384.mul_wide_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mul_wide_spec

/-- info: 'rind.armv7.nist.P384.sqr_wide_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sqr_wide_spec

/-- info: 'rind.armv7.nist.P384.split_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms split_spec

/-- info: 'rind.armv7.nist.P384.join_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms join_spec

/-- info: 'rind.armv7.nist.P384.reduce_n_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_selectznz_spec] -/
#guard_msgs in
#print axioms reduce_n_spec

/-- info: 'rind.armv7.nist.P384.reduce_p_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_selectznz_spec] -/
#guard_msgs in
#print axioms reduce_p_spec

/-- info: 'rind.armv7.nist.P384.bignum_mod_n384_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_selectznz_spec] -/
#guard_msgs in
#print axioms bignum_mod_n384_spec

/-- info: 'rind.armv7.nist.P384.bignum_tomont_p384_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_selectznz_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms bignum_tomont_p384_spec

/-- info: 'rind.armv7.nist.P384.bignum_demont_p384_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_from_montgomery_spec] -/
#guard_msgs in
#print axioms bignum_demont_p384_spec

/-- info: 'rind.armv7.nist.P384.bignum_neg_p384_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_opp_spec] -/
#guard_msgs in
#print axioms bignum_neg_p384_spec

/-- info: 'rind.armv7.nist.P384.bignum_add_p384_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_add_spec] -/
#guard_msgs in
#print axioms bignum_add_p384_spec

/-- info: 'rind.armv7.nist.P384.bignum_montmul_p384_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_selectznz_spec] -/
#guard_msgs in
#print axioms bignum_montmul_p384_spec

/-- info: 'rind.armv7.nist.P384.bignum_montsqr_p384_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_selectznz_spec] -/
#guard_msgs in
#print axioms bignum_montsqr_p384_spec

/-- info: 'rind.armv7.nist.P384.bignum_inv_p384_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_from_montgomery_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms bignum_inv_p384_spec

/-- info: 'rind.armv7.nist.P384.bignum_montmul_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_selectznz_spec] -/
#guard_msgs in
#print axioms bignum_montmul_spec

/-- info: 'rind.armv7.nist.P384.bignum_modadd_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_scalar_add_spec] -/
#guard_msgs in
#print axioms bignum_modadd_spec

/-- info: 'rind.armv7.nist.P384.bignum_demont_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_scalar_from_montgomery_spec] -/
#guard_msgs in
#print axioms bignum_demont_spec

/-- info: 'rind.armv7.nist.P384.bignum_modinv_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_scalar_from_montgomery_spec,
 fiat_p384_scalar_set_one_spec,
 fiat_p384_scalar_to_montgomery_spec,
 fiat_p384_selectznz_spec] -/
#guard_msgs in
#print axioms bignum_modinv_spec

/-- info: 'rind.armv7.nist.P384.p384_montjdouble_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_add_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_sub_spec] -/
#guard_msgs in
#print axioms p384_montjdouble_spec

/-- info: 'rind.armv7.nist.P384.p384_montjadd_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_nonzero_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_sub_spec] -/
#guard_msgs in
#print axioms p384_montjadd_spec

/-- info: 'rind.armv7.nist.P384.p384_montjmixadd_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_nonzero_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec] -/
#guard_msgs in
#print axioms p384_montjmixadd_spec

/-- info: 'rind.armv7.nist.P384.bignum_aff_point_select_p384_rows16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignum_aff_point_select_p384_rows16

/-- info: 'rind.armv7.nist.P384.bignum_jac_point_select_p384_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignum_jac_point_select_p384_spec

/-- info: 'rind.armv7.sha384_hashSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha512_block_data_order_neon_spec,
 rind.armv7.sha512_block_data_order_nohw_spec] -/
#guard_msgs in
#print axioms rind.armv7.sha384_hashSpec
