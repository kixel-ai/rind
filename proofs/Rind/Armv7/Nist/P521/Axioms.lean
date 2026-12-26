module
public import Rind.Armv7.Nist.P521.OrderOps
public import Rind.Armv7.Nist.P521.Multiply
public import Rind.Armv7.Nist.P521.Naf
public import Rind.Armv7.P521AgreementKeyLoad
public import Rind.Armv7.EcdsaPanicFree
public import Rind.Armv7.AgreePublicKey
import Rind.HypothesisWitness
import all Rind.FunsExternal
import all Rind.Armv7.FunsExternal
import Rind.Armv7.Nist.Witnesses
@[expose] public section
open rind.armv7.nist.P521

/-! Check the ARMv7 P-521 arithmetic, both verification walks, SHA-512,
and each key, signature and agreement API at its public boundary. -/

/-- info: 'rind.armv7.nist.P521.order_n521' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms order_n521

/-- info: 'rind.armv7.nist.P521.modinv_n521' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms modinv_n521

/-- info: 'rind.armv7.nist.P521.split_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms split_spec

/-- info: 'rind.armv7.nist.P521.join_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms join_spec

/-- info: 'rind.armv7.nist.P521.bignum_mod_n521_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignum_mod_n521_spec

/-- info: 'rind.armv7.nist.P521.mont_mul_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mont_mul_spec

/-- info: 'rind.armv7.nist.P521.mont_pow_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mont_pow_spec

/-- info: 'rind.armv7.nist.P521.bignum_montmul_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignum_montmul_spec

/-- info: 'rind.armv7.nist.P521.bignum_modadd_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignum_modadd_spec

/-- info: 'rind.armv7.nist.P521.bignum_demont_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignum_demont_spec

/-- info: 'rind.armv7.nist.P521.bignum_modinv_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignum_modinv_spec

/-- info: 'rind.armv7.nist.P521.fe_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fe_spec

/-- info: 'rind.armv7.nist.P521.words_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms words_spec

/-- info: 'rind.armv7.nist.P521.bignum_neg_p521_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p521_carry_spec,
 fiat_p521_opp_spec] -/
#guard_msgs in
#print axioms bignum_neg_p521_spec

/-- info: 'rind.armv7.nist.P521.bignum_add_p521_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p521_add_spec,
 fiat_p521_carry_spec] -/
#guard_msgs in
#print axioms bignum_add_p521_spec

/-- info: 'rind.armv7.nist.P521.bignum_mul_p521_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p521_carry_mul_spec,
 fiat_p521_relax_spec] -/
#guard_msgs in
#print axioms bignum_mul_p521_spec

/-- info: 'rind.armv7.nist.P521.bignum_sqr_p521_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p521_carry_square_spec,
 fiat_p521_relax_spec] -/
#guard_msgs in
#print axioms bignum_sqr_p521_spec

/-- info: 'rind.armv7.nist.P521.bignum_inv_p521_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_relax_spec] -/
#guard_msgs in
#print axioms bignum_inv_p521_spec

/-- info: 'rind.armv7.nist.P521.double_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_relax_spec,
 fiat_p521_sub_spec] -/
#guard_msgs in
#print axioms double_spec

/-- info: 'rind.armv7.nist.P521.add_spec_points' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_relax_spec,
 fiat_p521_sub_spec] -/
#guard_msgs in
#print axioms add_spec_points

/-- info: 'rind.armv7.nist.P521.mix_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_relax_spec,
 fiat_p521_sub_spec] -/
#guard_msgs in
#print axioms mix_spec

/-- info: 'rind.armv7.nist.P521.select_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms select_row

/-- info: 'rind.armv7.nist.P521.p521_jscalarmul_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_opp_spec,
 fiat_p521_relax_spec,
 fiat_p521_selectznz_spec,
 fiat_p521_sub_spec] -/
#guard_msgs in
#print axioms p521_jscalarmul_spec

/-- info: 'rind.armv7.nist.P521.from_nafs_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_opp_spec,
 fiat_p521_relax_spec,
 fiat_p521_sub_spec] -/
#guard_msgs in
#print axioms from_nafs_spec

/-- info: 'rind.armv7.sha512_hashSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha512_block_data_order_neon_spec_generated,
 rind.armv7.sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms rind.armv7.sha512_hashSpec

/-- info: 'rind.armv7.P521.multiply_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_opp_spec,
 fiat_p521_relax_spec,
 fiat_p521_selectznz_spec,
 fiat_p521_sub_spec] -/
#guard_msgs in
#print axioms rind.armv7.P521.multiply_spec

/-- info: 'rind.armv7.P521.base_multiply_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_opp_spec,
 fiat_p521_relax_spec,
 fiat_p521_sub_spec] -/
#guard_msgs in
#print axioms rind.armv7.P521.base_multiply_spec

/-- info: 'rind.armv7.P521.twin_multiply_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_opp_spec,
 fiat_p521_relax_spec,
 fiat_p521_sub_spec] -/
#guard_msgs in
#print axioms rind.armv7.P521.twin_multiply_spec

/-- info: 'rind.armv7.P521.sliced_multiply_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_opp_spec,
 fiat_p521_relax_spec,
 fiat_p521_sub_spec] -/
#guard_msgs in
#print axioms rind.armv7.P521.sliced_multiply_spec

/-- info: 'rind.armv7.P521.scalar_demont_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.armv7.P521.scalar_demont_spec

/-- info: 'rind.armv7.p521_oid_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.armv7.p521_oid_spec

/-- info: 'rind.armv7.p521_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_opp_spec,
 fiat_p521_relax_spec,
 fiat_p521_selectznz_spec,
 fiat_p521_sub_spec] -/
#guard_msgs in
#print axioms rind.armv7.p521_agree

/-- info: rind.armv7.witness.p521Agree witnesses rind.armv7.p521_agree_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p521_agree_panic_free using rind.armv7.witness.p521Agree

/-- info: 'rind.armv7.p521_agree_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_opp_spec,
 fiat_p521_relax_spec,
 fiat_p521_selectznz_spec,
 fiat_p521_sub_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms rind.armv7.p521_agree_panic_free

/-- info: rind.armv7.witness.p521ParseAgree witnesses rind.armv7.p521_new_agree; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p521_new_agree using rind.armv7.witness.p521ParseAgree

/-- info: 'rind.armv7.p521_new_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_opp_spec,
 fiat_p521_relax_spec,
 fiat_p521_selectznz_spec,
 fiat_p521_sub_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms rind.armv7.p521_new_agree

/-- info: rind.armv7.witness.p521ParseAgree witnesses rind.armv7.p521_from_spki_agree; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p521_from_spki_agree using rind.armv7.witness.p521ParseAgree

/-- info: 'rind.armv7.p521_from_spki_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_opp_spec,
 fiat_p521_relax_spec,
 fiat_p521_selectznz_spec,
 fiat_p521_sub_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms rind.armv7.p521_from_spki_agree

/-- info: 'rind.armv7.p521_shared_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.armv7.p521_shared_secret

/-- info: 'rind.armv7.p521_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_opp_spec,
 fiat_p521_relax_spec,
 fiat_p521_sub_spec] -/
#guard_msgs in
#print axioms rind.armv7.p521_generate

/-- info: 'rind.armv7.p521_from_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_opp_spec,
 fiat_p521_relax_spec,
 fiat_p521_sub_spec] -/
#guard_msgs in
#print axioms rind.armv7.p521_from_scalar

/-- info: rind.armv7.witness.load witnesses rind.armv7.p521_from_scalar_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p521_from_scalar_panic_free using rind.armv7.witness.load

/-- info: 'rind.armv7.p521_from_scalar_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_opp_spec,
 fiat_p521_relax_spec,
 fiat_p521_sub_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms rind.armv7.p521_from_scalar_panic_free

/-- info: 'rind.armv7.p521_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_opp_spec,
 fiat_p521_relax_spec,
 fiat_p521_sub_spec] -/
#guard_msgs in
#print axioms rind.armv7.p521_from_pkcs8

/-- info: rind.armv7.witness.load witnesses rind.armv7.p521_from_pkcs8_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p521_from_pkcs8_panic_free using rind.armv7.witness.load

/-- info: 'rind.armv7.p521_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_opp_spec,
 fiat_p521_relax_spec,
 fiat_p521_sub_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms rind.armv7.p521_from_pkcs8_panic_free

/-- info: 'rind.armv7.p521_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_opp_spec,
 fiat_p521_relax_spec,
 fiat_p521_sub_spec] -/
#guard_msgs in
#print axioms rind.armv7.p521_from_sec1

/-- info: rind.armv7.witness.load witnesses rind.armv7.p521_from_sec1_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p521_from_sec1_panic_free using rind.armv7.witness.load

/-- info: 'rind.armv7.p521_from_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_opp_spec,
 fiat_p521_relax_spec,
 fiat_p521_sub_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms rind.armv7.p521_from_sec1_panic_free

/-- info: 'rind.armv7.p521_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.armv7.p521_public_key

/-- info: 'rind.armv7.p521_ecdsa_generate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_opp_spec,
 fiat_p521_relax_spec,
 fiat_p521_sub_spec] -/
#guard_msgs in
#print axioms rind.armv7.p521_ecdsa_generate

/-- info: 'rind.armv7.p521_ecdsa_from_scalar_and_public_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_opp_spec,
 fiat_p521_relax_spec,
 fiat_p521_sub_spec] -/
#guard_msgs in
#print axioms rind.armv7.p521_ecdsa_from_scalar_and_public_key

/-- info: rind.armv7.witness.ecdsaFromScalar witnesses rind.armv7.p521_ecdsa_from_scalar_and_public_key_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p521_ecdsa_from_scalar_and_public_key_panic_free using rind.armv7.witness.ecdsaFromScalar

/-- info: 'rind.armv7.p521_ecdsa_from_scalar_and_public_key_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_opp_spec,
 fiat_p521_relax_spec,
 fiat_p521_sub_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms rind.armv7.p521_ecdsa_from_scalar_and_public_key_panic_free

/-- info: 'rind.armv7.p521_ecdsa_from_pkcs8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_opp_spec,
 fiat_p521_relax_spec,
 fiat_p521_sub_spec] -/
#guard_msgs in
#print axioms rind.armv7.p521_ecdsa_from_pkcs8

/-- info: rind.armv7.witness.ecdsaLoad witnesses rind.armv7.p521_ecdsa_from_pkcs8_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p521_ecdsa_from_pkcs8_panic_free using rind.armv7.witness.ecdsaLoad

/-- info: 'rind.armv7.p521_ecdsa_from_pkcs8_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_opp_spec,
 fiat_p521_relax_spec,
 fiat_p521_sub_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms rind.armv7.p521_ecdsa_from_pkcs8_panic_free

/-- info: 'rind.armv7.p521_ecdsa_from_sec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_opp_spec,
 fiat_p521_relax_spec,
 fiat_p521_sub_spec] -/
#guard_msgs in
#print axioms rind.armv7.p521_ecdsa_from_sec1

/-- info: rind.armv7.witness.ecdsaLoad witnesses rind.armv7.p521_ecdsa_from_sec1_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p521_ecdsa_from_sec1_panic_free using rind.armv7.witness.ecdsaLoad

/-- info: 'rind.armv7.p521_ecdsa_from_sec1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_opp_spec,
 fiat_p521_relax_spec,
 fiat_p521_sub_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms rind.armv7.p521_ecdsa_from_sec1_panic_free

/-- info: 'rind.armv7.p521_ecdsa_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha512_block_data_order_neon_spec_generated,
 rind.armv7.sha512_block_data_order_nohw_spec_generated,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_opp_spec,
 fiat_p521_relax_spec,
 fiat_p521_sub_spec] -/
#guard_msgs in
#print axioms rind.armv7.p521_ecdsa_sign

/-- info: 'rind.armv7.p521_ecdsa_key_pair_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.armv7.p521_ecdsa_key_pair_public_key

/-- info: 'rind.armv7.p521_ecdsa_key_pair_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha512_block_data_order_neon_spec_generated,
 rind.armv7.sha512_block_data_order_nohw_spec_generated,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_opp_spec,
 fiat_p521_relax_spec,
 fiat_p521_sub_spec] -/
#guard_msgs in
#print axioms rind.armv7.p521_ecdsa_key_pair_verify

/-- info: 'rind.armv7.p521_ecdsa_from_uncompressed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha512_block_data_order_neon_spec_generated,
 rind.armv7.sha512_block_data_order_nohw_spec_generated,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_opp_spec,
 fiat_p521_relax_spec,
 fiat_p521_sub_spec] -/
#guard_msgs in
#print axioms rind.armv7.p521_ecdsa_from_uncompressed

/-- info: 'rind.armv7.p521_ecdsa_from_uncompressed_asn1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha512_block_data_order_neon_spec_generated,
 rind.armv7.sha512_block_data_order_nohw_spec_generated,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_opp_spec,
 fiat_p521_relax_spec,
 fiat_p521_sub_spec] -/
#guard_msgs in
#print axioms rind.armv7.p521_ecdsa_from_uncompressed_asn1

/-- info: 'rind.armv7.p521_ecdsa_public_key_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha512_block_data_order_neon_spec_generated,
 rind.armv7.sha512_block_data_order_nohw_spec_generated,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_opp_spec,
 fiat_p521_relax_spec,
 fiat_p521_sub_spec] -/
#guard_msgs in
#print axioms rind.armv7.p521_ecdsa_public_key_new

/-- info: rind.armv7.witness.p521Sha384Safe witnesses rind.armv7.p521_ecdsa_verify_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ o, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p521_ecdsa_verify_panic_free using rind.armv7.witness.p521Sha384Safe

/-- info: 'rind.armv7.p521_ecdsa_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha512_block_data_order_neon_spec_generated,
 rind.armv7.sha512_block_data_order_nohw_spec_generated,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_opp_spec,
 fiat_p521_relax_spec,
 fiat_p521_sub_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms rind.armv7.p521_ecdsa_verify_panic_free

/-- info: 'rind.armv7.p521_ecdsa_public_key_new_asn1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha512_block_data_order_neon_spec_generated,
 rind.armv7.sha512_block_data_order_nohw_spec_generated,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_opp_spec,
 fiat_p521_relax_spec,
 fiat_p521_sub_spec] -/
#guard_msgs in
#print axioms rind.armv7.p521_ecdsa_public_key_new_asn1

/-- info: rind.armv7.witness.p521Sha384Safe witnesses rind.armv7.p521_ecdsa_verify_asn1_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ o, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p521_ecdsa_verify_asn1_panic_free using rind.armv7.witness.p521Sha384Safe

/-- info: 'rind.armv7.p521_ecdsa_verify_asn1_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha512_block_data_order_neon_spec_generated,
 rind.armv7.sha512_block_data_order_nohw_spec_generated,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_opp_spec,
 fiat_p521_relax_spec,
 fiat_p521_sub_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms rind.armv7.p521_ecdsa_verify_asn1_panic_free

/-- info: rind.armv7.witness.p521Sha256Safe witnesses rind.armv7.p521_ecdsa_sha256_verify_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, rind.armv7.low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs in
#check_witness rind.armv7.p521_ecdsa_sha256_verify_panic_free using rind.armv7.witness.p521Sha256Safe

/-- info: 'rind.armv7.p521_ecdsa_sha256_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha256_block_data_order_hw_spec_generated,
 rind.armv7.sha256_block_data_order_neon_spec_generated,
 rind.armv7.sha256_block_data_order_nohw_spec_generated,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_opp_spec,
 fiat_p521_relax_spec,
 fiat_p521_sub_spec] -/
#guard_msgs in
#print axioms rind.armv7.p521_ecdsa_sha256_verify_panic_free

/-- info: rind.armv7.witness.p521Sha256Safe witnesses rind.armv7.p521_ecdsa_sha256_spki_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     (∃ t, rind.armv7.low.arm.cpu.HaveCryptoExt.check = Aeneas.Std.Result.ok t) ∧
       ∃ t, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok t] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p521_ecdsa_sha256_spki_panic_free using rind.armv7.witness.p521Sha256Safe

/-- info: 'rind.armv7.p521_ecdsa_sha256_spki_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha256_block_data_order_hw_spec_generated,
 rind.armv7.sha256_block_data_order_neon_spec_generated,
 rind.armv7.sha256_block_data_order_nohw_spec_generated,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_opp_spec,
 fiat_p521_relax_spec,
 fiat_p521_sub_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms rind.armv7.p521_ecdsa_sha256_spki_panic_free

/-- info: rind.armv7.witness.p521Sha384Safe witnesses rind.armv7.p521_ecdsa_sha384_verify_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ o, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness rind.armv7.p521_ecdsa_sha384_verify_panic_free using rind.armv7.witness.p521Sha384Safe

/-- info: 'rind.armv7.p521_ecdsa_sha384_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha512_block_data_order_neon_spec_generated,
 rind.armv7.sha512_block_data_order_nohw_spec_generated,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_opp_spec,
 fiat_p521_relax_spec,
 fiat_p521_sub_spec] -/
#guard_msgs in
#print axioms rind.armv7.p521_ecdsa_sha384_verify_panic_free

/-- info: rind.armv7.witness.p521Sha384Safe witnesses rind.armv7.p521_ecdsa_sha384_spki_panic_free; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ o, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness rind.armv7.p521_ecdsa_sha384_spki_panic_free using rind.armv7.witness.p521Sha384Safe

/-- info: 'rind.armv7.p521_ecdsa_sha384_spki_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha512_block_data_order_neon_spec_generated,
 rind.armv7.sha512_block_data_order_nohw_spec_generated,
 fiat_p521_add_spec,
 fiat_p521_carry_mul_spec,
 fiat_p521_carry_spec,
 fiat_p521_carry_square_spec,
 fiat_p521_opp_spec,
 fiat_p521_relax_spec,
 fiat_p521_sub_spec] -/
#guard_msgs in
#print axioms rind.armv7.p521_ecdsa_sha384_spki_panic_free
