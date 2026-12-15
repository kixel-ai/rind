module
public import Rind.Armv7.P256AgreementKeyLoad
public import Rind.Armv7.EcdsaPublicKey
public import Rind.Armv7.Nist.OrderOps
public import Rind.Armv7.Nist.P384.Axioms
public import Rind.Armv7.DerDecode
public import Rind.Armv7.P256Table
public import Rind.Der.EcdsaSig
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

/-- info: 'rind.armv7.nist.sqr_wide_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sqr_wide_spec

/-- info: 'rind.armv7.nist.split_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms split_spec

/-- info: 'rind.armv7.nist.join_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms join_spec

/-- info: 'rind.armv7.nist.reduce_n_spec' depends on axioms: [propext, Classical.choice, Quot.sound, fiat_p256_selectznz_spec] -/
#guard_msgs in
#print axioms reduce_n_spec

/-- info: 'rind.armv7.nist.reduce_p_spec' depends on axioms: [propext, Classical.choice, Quot.sound, fiat_p256_selectznz_spec] -/
#guard_msgs in
#print axioms reduce_p_spec

/-- info: 'rind.armv7.nist.fs_mul_spec' depends on axioms: [propext, Classical.choice, Quot.sound, fiat_p256_selectznz_spec] -/
#guard_msgs in
#print axioms fs_mul_spec

/-- info: 'rind.armv7.nist.fs_sqr_spec' depends on axioms: [propext, Classical.choice, Quot.sound, fiat_p256_selectznz_spec] -/
#guard_msgs in
#print axioms fs_sqr_spec

/-- info: 'rind.armv7.nist.bignum_mod_n256_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_selectznz_spec] -/
#guard_msgs in
#print axioms bignum_mod_n256_spec

/-- info: 'rind.armv7.nist.bignum_tomont_p256_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_selectznz_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs in
#print axioms bignum_tomont_p256_spec

/-- info: 'rind.armv7.nist.bignum_demont_p256_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_from_montgomery_spec] -/
#guard_msgs in
#print axioms bignum_demont_p256_spec

/-- info: 'rind.armv7.nist.bignum_neg_p256_spec' depends on axioms: [propext, Classical.choice, Quot.sound, fiat_p256_opp_spec] -/
#guard_msgs in
#print axioms bignum_neg_p256_spec

/-- info: 'rind.armv7.nist.bignum_add_p256_spec' depends on axioms: [propext, Classical.choice, Quot.sound, fiat_p256_add_spec] -/
#guard_msgs in
#print axioms bignum_add_p256_spec

/-- info: 'rind.armv7.nist.bignum_montmul_p256_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_selectznz_spec] -/
#guard_msgs in
#print axioms bignum_montmul_p256_spec

/-- info: 'rind.armv7.nist.bignum_montsqr_p256_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_selectznz_spec] -/
#guard_msgs in
#print axioms bignum_montsqr_p256_spec

/-- info: 'rind.armv7.nist.bignum_inv_p256_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_from_montgomery_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs in
#print axioms bignum_inv_p256_spec

/-- info: 'rind.armv7.nist.select_point_spec' depends on axioms: [propext, Classical.choice, Quot.sound, fiat_p256_selectznz_spec] -/
#guard_msgs in
#print axioms select_point_spec

/-- info: 'rind.armv7.nist.p256_montjdouble_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_add_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_sub_spec] -/
#guard_msgs in
#print axioms p256_montjdouble_spec

/-- info: 'rind.armv7.nist.p256_montjadd_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_nonzero_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_sub_spec] -/
#guard_msgs in
#print axioms p256_montjadd_spec

/-- info: 'rind.armv7.nist.p256_montjmixadd_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_nonzero_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec] -/
#guard_msgs in
#print axioms p256_montjmixadd_spec

/-- info: 'rind.armv7.tabulated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.armv7.tabulated

/-- info: 'rind.armv7.Naf.naf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.armv7.Naf.naf_spec

/-- info: 'rind.armv7.p256_oid_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.armv7.p256_oid_spec

/-- info: 'rind.armv7.sec1_decode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.armv7.sec1_decode_spec

/-- info: 'rind.armv7.sec1_decode_pkcs8_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.armv7.sec1_decode_pkcs8_spec

/-- info: 'rind.der.der_to_fixed_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.der.der_to_fixed_correct

/-- info: 'rind.armv7.nist.fs_invert_spec' depends on axioms: [propext, Classical.choice, Quot.sound, fiat_p256_selectznz_spec] -/
#guard_msgs in
#print axioms fs_invert_spec

/-- info: 'rind.armv7.nist.bignum_montmul_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_selectznz_spec] -/
#guard_msgs in
#print axioms bignum_montmul_spec

/-- info: 'rind.armv7.nist.bignum_modadd_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_scalar_add_spec] -/
#guard_msgs in
#print axioms bignum_modadd_spec

/-- info: 'rind.armv7.nist.bignum_demont_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_scalar_from_montgomery_spec] -/
#guard_msgs in
#print axioms bignum_demont_spec

/-- info: 'rind.armv7.nist.bignum_modinv_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_scalar_from_montgomery_spec,
 fiat_p256_scalar_to_montgomery_spec,
 fiat_p256_selectznz_spec] -/
#guard_msgs in
#print axioms bignum_modinv_spec

/-- info: 'rind.armv7.nist.p256_montjscalarmul_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_add_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_sub_spec] -/
#guard_msgs in
#print axioms p256_montjscalarmul_spec

/-- info: 'rind.armv7.p256_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p256_agree

/-- info: 'rind.armv7.p256_shared_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.armv7.p256_shared_secret

/-- info: 'rind.armv7.nist.p256_scalarmulbase_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec] -/
#guard_msgs in
#print axioms p256_scalarmulbase_spec

/-- info: 'rind.armv7.nist.bignum_mux_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignum_mux_spec

/-- info: 'rind.armv7.p256_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p256_generate

/-- info: 'rind.armv7.p256_from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p256_from_scalar

/-- info: 'rind.armv7.p256_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p256_from_pkcs8

/-- info: 'rind.armv7.p256_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p256_from_sec1

/-- info: 'rind.armv7.p256_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.armv7.p256_public_key

/-- info: 'rind.armv7.p256_ecdsa_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p256_ecdsa_generate

/-- info: 'rind.armv7.p256_ecdsa_from_scalar_and_public_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p256_ecdsa_from_scalar_and_public_key

/-- info: 'rind.armv7.p256_ecdsa_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p256_ecdsa_from_pkcs8

/-- info: 'rind.armv7.p256_ecdsa_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p256_ecdsa_from_sec1

/-- info: 'rind.armv7.p256_ecdsa_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha256_block_data_order_hw_spec_generated,
 rind.armv7.sha256_block_data_order_neon_spec_generated,
 rind.armv7.sha256_block_data_order_nohw_spec_generated,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_scalar_add_spec,
 fiat_p256_scalar_from_montgomery_spec,
 fiat_p256_scalar_to_montgomery_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p256_ecdsa_sign

/-- info: 'rind.armv7.p256_ecdsa_key_pair_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.armv7.p256_ecdsa_key_pair_public_key

/-- info: 'rind.armv7.p256_ecdsa_key_pair_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha256_block_data_order_hw_spec_generated,
 rind.armv7.sha256_block_data_order_neon_spec_generated,
 rind.armv7.sha256_block_data_order_nohw_spec_generated,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_scalar_from_montgomery_spec,
 fiat_p256_scalar_to_montgomery_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p256_ecdsa_key_pair_verify

/-- info: 'rind.armv7.p256_ecdsa_public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha256_block_data_order_hw_spec_generated,
 rind.armv7.sha256_block_data_order_neon_spec_generated,
 rind.armv7.sha256_block_data_order_nohw_spec_generated,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_scalar_from_montgomery_spec,
 fiat_p256_scalar_to_montgomery_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p256_ecdsa_public_key_new

/-- info: 'rind.armv7.p256_ecdsa_public_key_new_asn1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha256_block_data_order_hw_spec_generated,
 rind.armv7.sha256_block_data_order_neon_spec_generated,
 rind.armv7.sha256_block_data_order_nohw_spec_generated,
 fiat_p256_add_spec,
 fiat_p256_from_montgomery_spec,
 fiat_p256_nonzero_spec,
 fiat_p256_opp_spec,
 fiat_p256_scalar_from_montgomery_spec,
 fiat_p256_scalar_to_montgomery_spec,
 fiat_p256_selectznz_spec,
 fiat_p256_set_one_spec,
 fiat_p256_sub_spec,
 fiat_p256_to_montgomery_spec] -/
#guard_msgs in
#print axioms rind.armv7.p256_ecdsa_public_key_new_asn1
