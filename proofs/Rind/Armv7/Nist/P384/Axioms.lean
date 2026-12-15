module
public import Rind.Armv7.Nist.P384.OrderOps
public import Rind.Armv7.Nist.P384.Coordinates
public import Rind.Armv7.Nist.P384.Row
public import Rind.Armv7.P384AgreementKeyLoad
public import Rind.Armv7.EcdsaPublicKey
@[expose] public section
open rind.armv7.nist.P384

/-! Pin the dependencies of the ARMv7 P-384 arithmetic, SHA-384 and public APIs. -/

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
 rind.armv7.sha512_block_data_order_neon_spec_generated,
 rind.armv7.sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms rind.armv7.sha384_hashSpec

/-- info: 'rind.armv7.P384.tabulated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.armv7.P384.tabulated

/-- info: 'rind.armv7.P384.precomp_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_add_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_sub_spec] -/
#guard_msgs in
#print axioms rind.armv7.P384.precomp_spec

/-- info: 'rind.armv7.P384.multiply_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_add_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_sub_spec] -/
#guard_msgs in
#print axioms rind.armv7.P384.multiply_spec

/-- info: 'rind.armv7.P384.base_multiply_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_add_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec] -/
#guard_msgs in
#print axioms rind.armv7.P384.base_multiply_spec

/-- info: 'rind.armv7.P384.twin_multiply_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_add_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec] -/
#guard_msgs in
#print axioms rind.armv7.P384.twin_multiply_spec

/-- info: 'rind.armv7.P384.scalar_demont_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_scalar_from_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.P384.scalar_demont_spec

/-- info: 'rind.armv7.p384_oid_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.armv7.p384_oid_spec

/-- info: 'rind.armv7.p384_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p384_agree

/-- info: 'rind.armv7.p384_shared_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.armv7.p384_shared_secret

/-- info: 'rind.armv7.p384_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p384_generate

/-- info: 'rind.armv7.p384_from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p384_from_scalar

/-- info: 'rind.armv7.p384_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p384_from_pkcs8

/-- info: 'rind.armv7.p384_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p384_from_sec1

/-- info: 'rind.armv7.p384_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.armv7.p384_public_key

/-- info: 'rind.armv7.p384_ecdsa_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p384_ecdsa_generate

/-- info: 'rind.armv7.p384_ecdsa_from_scalar_and_public_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p384_ecdsa_from_scalar_and_public_key

/-- info: 'rind.armv7.p384_ecdsa_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p384_ecdsa_from_pkcs8

/-- info: 'rind.armv7.p384_ecdsa_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p384_ecdsa_from_sec1

/-- info: 'rind.armv7.p384_ecdsa_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha512_block_data_order_neon_spec_generated,
 rind.armv7.sha512_block_data_order_nohw_spec_generated,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_scalar_add_spec,
 fiat_p384_scalar_from_montgomery_spec,
 fiat_p384_scalar_set_one_spec,
 fiat_p384_scalar_to_montgomery_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p384_ecdsa_sign

/-- info: 'rind.armv7.p384_ecdsa_key_pair_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.armv7.p384_ecdsa_key_pair_public_key

/-- info: 'rind.armv7.p384_ecdsa_key_pair_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha512_block_data_order_neon_spec_generated,
 rind.armv7.sha512_block_data_order_nohw_spec_generated,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_scalar_from_montgomery_spec,
 fiat_p384_scalar_set_one_spec,
 fiat_p384_scalar_to_montgomery_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p384_ecdsa_key_pair_verify

/-- info: 'rind.armv7.p384_ecdsa_from_uncompressed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha512_block_data_order_neon_spec_generated,
 rind.armv7.sha512_block_data_order_nohw_spec_generated,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_scalar_from_montgomery_spec,
 fiat_p384_scalar_set_one_spec,
 fiat_p384_scalar_to_montgomery_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p384_ecdsa_from_uncompressed

/-- info: 'rind.armv7.p384_ecdsa_from_uncompressed_asn1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha512_block_data_order_neon_spec_generated,
 rind.armv7.sha512_block_data_order_nohw_spec_generated,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_scalar_from_montgomery_spec,
 fiat_p384_scalar_set_one_spec,
 fiat_p384_scalar_to_montgomery_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p384_ecdsa_from_uncompressed_asn1

/-- info: 'rind.armv7.p384_ecdsa_public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha512_block_data_order_neon_spec_generated,
 rind.armv7.sha512_block_data_order_nohw_spec_generated,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_scalar_from_montgomery_spec,
 fiat_p384_scalar_set_one_spec,
 fiat_p384_scalar_to_montgomery_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p384_ecdsa_public_key_new

/-- info: 'rind.armv7.p384_ecdsa_public_key_new_asn1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha512_block_data_order_neon_spec_generated,
 rind.armv7.sha512_block_data_order_nohw_spec_generated,
 fiat_p384_add_spec,
 fiat_p384_from_montgomery_spec,
 fiat_p384_nonzero_spec,
 fiat_p384_opp_spec,
 fiat_p384_scalar_from_montgomery_spec,
 fiat_p384_scalar_set_one_spec,
 fiat_p384_scalar_to_montgomery_spec,
 fiat_p384_selectznz_spec,
 fiat_p384_set_one_spec,
 fiat_p384_sub_spec,
 fiat_p384_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p384_ecdsa_public_key_new_asn1
