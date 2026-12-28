module
public import Rind.Armv7.Nist.P521.OrderOps
public import Rind.Armv7.Nist.P521.Multiply
public import Rind.Armv7.Nist.P521.Naf
public import Rind.Armv7.P521AgreementKeyLoad
public import Rind.Armv7.EcdsaPanicFree
import Rind.Armv7.WitnessMarks
import all Rind.FunsExternal
import all Rind.Armv7.FunsExternal
import Rind.Armv7.Nist.Witnesses
@[expose] public section
set_option rind.requireWitness true
open rind.armv7.nist.P521

/-! Check the ARMv7 P-521 arithmetic, both verification walks, SHA-512,
and each key, signature and agreement API at its public boundary. -/

/-- info: rind.witness.noArguments witnesses rind.armv7.nist.P521.order_n521; outside facts: [] -/
#guard_msgs in
#check_witness order_n521 using rind.witness.noArguments

/-- info: 'rind.armv7.nist.P521.order_n521' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms order_n521

/-- info: rind.armv7.witness.modinv witnesses rind.armv7.nist.P521.modinv_n521; outside facts: [] -/
#guard_msgs in
#check_witness modinv_n521 using rind.armv7.witness.modinv

/-- info: 'rind.armv7.nist.P521.modinv_n521' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms modinv_n521

/-- info: rind.armv7.witness.p521arith.word witnesses rind.armv7.nist.P521.split_spec; outside facts: [] -/
#guard_msgs in
#check_witness split_spec using rind.armv7.witness.p521arith.word

/-- info: 'rind.armv7.nist.P521.split_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms split_spec

/-- info: rind.armv7.witness.p521arith.join witnesses rind.armv7.nist.P521.join_spec; outside facts: [] -/
#guard_msgs in
#check_witness join_spec using rind.armv7.witness.p521arith.join

/-- info: 'rind.armv7.nist.P521.join_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms join_spec

/-- info: rind.armv7.witness.p521arith.unary witnesses rind.armv7.nist.P521.bignum_mod_n521_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_mod_n521_spec using rind.armv7.witness.p521arith.unary

/-- info: 'rind.armv7.nist.P521.bignum_mod_n521_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignum_mod_n521_spec

/-- info: rind.armv7.witness.p521arith.montMul witnesses rind.armv7.nist.P521.mont_mul_spec; outside facts: [] -/
#guard_msgs in
#check_witness mont_mul_spec using rind.armv7.witness.p521arith.montMul

/-- info: 'rind.armv7.nist.P521.mont_mul_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mont_mul_spec

/-- info: rind.armv7.witness.p521arith.montPow witnesses rind.armv7.nist.P521.mont_pow_spec; outside facts: [] -/
#guard_msgs in
#check_witness mont_pow_spec using rind.armv7.witness.p521arith.montPow

/-- info: 'rind.armv7.nist.P521.mont_pow_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mont_pow_spec

/-- info: rind.armv7.witness.p521arith.orderBinary witnesses rind.armv7.nist.P521.bignum_montmul_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_montmul_spec using rind.armv7.witness.p521arith.orderBinary

/-- info: 'rind.armv7.nist.P521.bignum_montmul_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignum_montmul_spec

/-- info: rind.armv7.witness.p521arith.orderBinary witnesses rind.armv7.nist.P521.bignum_modadd_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_modadd_spec using rind.armv7.witness.p521arith.orderBinary

/-- info: 'rind.armv7.nist.P521.bignum_modadd_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignum_modadd_spec

/-- info: rind.armv7.witness.p521arith.orderUnary witnesses rind.armv7.nist.P521.bignum_demont_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_demont_spec using rind.armv7.witness.p521arith.orderUnary

/-- info: 'rind.armv7.nist.P521.bignum_demont_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignum_demont_spec

/-- info: rind.armv7.witness.p521arith.orderInverse witnesses rind.armv7.nist.P521.bignum_modinv_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_modinv_spec using rind.armv7.witness.p521arith.orderInverse

/-- info: 'rind.armv7.nist.P521.bignum_modinv_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bignum_modinv_spec

/-- info: rind.armv7.witness.p521arith.word witnesses rind.armv7.nist.P521.fe_spec; outside facts: [] -/
#guard_msgs in
#check_witness fe_spec using rind.armv7.witness.p521arith.word

/-- info: 'rind.armv7.nist.P521.fe_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fe_spec

/-- info: rind.armv7.witness.p521arith.encoded witnesses rind.armv7.nist.P521.words_spec; outside facts: [] -/
#guard_msgs in
#check_witness words_spec using rind.armv7.witness.p521arith.encoded

/-- info: 'rind.armv7.nist.P521.words_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms words_spec

/-- info: rind.armv7.witness.p521arith.unary witnesses rind.armv7.nist.P521.bignum_neg_p521_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_neg_p521_spec using rind.armv7.witness.p521arith.unary

/-- info: 'rind.armv7.nist.P521.bignum_neg_p521_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p521_carry_spec,
 fiat_p521_opp_spec] -/
#guard_msgs in
#print axioms bignum_neg_p521_spec

/-- info: rind.armv7.witness.p521arith.binary witnesses rind.armv7.nist.P521.bignum_add_p521_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_add_p521_spec using rind.armv7.witness.p521arith.binary

/-- info: 'rind.armv7.nist.P521.bignum_add_p521_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p521_add_spec,
 fiat_p521_carry_spec] -/
#guard_msgs in
#print axioms bignum_add_p521_spec

/-- info: rind.armv7.witness.p521arith.binary witnesses rind.armv7.nist.P521.bignum_mul_p521_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_mul_p521_spec using rind.armv7.witness.p521arith.binary

/-- info: 'rind.armv7.nist.P521.bignum_mul_p521_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p521_carry_mul_spec,
 fiat_p521_relax_spec] -/
#guard_msgs in
#print axioms bignum_mul_p521_spec

/-- info: rind.armv7.witness.p521arith.unary witnesses rind.armv7.nist.P521.bignum_sqr_p521_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_sqr_p521_spec using rind.armv7.witness.p521arith.unary

/-- info: 'rind.armv7.nist.P521.bignum_sqr_p521_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 fiat_p521_carry_square_spec,
 fiat_p521_relax_spec] -/
#guard_msgs in
#print axioms bignum_sqr_p521_spec

/-- info: rind.armv7.witness.p521arith.unary witnesses rind.armv7.nist.P521.bignum_inv_p521_spec; outside facts: [] -/
#guard_msgs in
#check_witness bignum_inv_p521_spec using rind.armv7.witness.p521arith.unary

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

/-- info: rind.armv7.witness.p521arith.double witnesses rind.armv7.nist.P521.double_spec; outside facts: [] -/
#guard_msgs in
#check_witness double_spec using rind.armv7.witness.p521arith.double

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

/-- info: rind.armv7.witness.p521arith.jacAdd witnesses rind.armv7.nist.P521.add_spec_points; outside facts: [] -/
#guard_msgs in
#check_witness add_spec_points using rind.armv7.witness.p521arith.jacAdd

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

/-- info: rind.armv7.witness.p521arith.mixAdd witnesses rind.armv7.nist.P521.mix_spec; outside facts: [] -/
#guard_msgs in
#check_witness mix_spec using rind.armv7.witness.p521arith.mixAdd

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

/-- info: rind.armv7.witness.p521arith.affineRow witnesses rind.armv7.nist.P521.select_row; outside facts: [] -/
#guard_msgs in
#check_witness select_row using rind.armv7.witness.p521arith.affineRow

/-- info: 'rind.armv7.nist.P521.select_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms select_row

/-- info: rind.armv7.witness.p521arith.jacMultiply witnesses rind.armv7.nist.P521.p521_jscalarmul_spec; outside facts: [] -/
#guard_msgs in
#check_witness p521_jscalarmul_spec using rind.armv7.witness.p521arith.jacMultiply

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

/-- info: rind.armv7.witness.p521arith.nafs witnesses rind.armv7.nist.P521.from_nafs_spec; outside facts: [] -/
#guard_msgs in
#check_witness from_nafs_spec using rind.armv7.witness.p521arith.nafs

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

/-- info: rind.armv7.witness.sha384 witnesses rind.armv7.sha512_hashSpec; outside facts: [(∃ e, rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ o, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.sha512_hashSpec using rind.armv7.witness.sha384

/-- info: 'rind.armv7.sha512_hashSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.armv7.sha512_block_data_order_neon_spec_generated,
 rind.armv7.sha512_block_data_order_nohw_spec_generated] -/
#guard_msgs in
#print axioms rind.armv7.sha512_hashSpec

/-- info: rind.armv7.witness.p521arith.multiply witnesses rind.armv7.P521.multiply_spec; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.P521.multiply_spec using rind.armv7.witness.p521arith.multiply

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

/-- info: rind.armv7.witness.p521arith.base witnesses rind.armv7.P521.base_multiply_spec; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.P521.base_multiply_spec using rind.armv7.witness.p521arith.base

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

/-- info: rind.armv7.witness.p521arith.twin witnesses rind.armv7.P521.twin_multiply_spec; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.P521.twin_multiply_spec using rind.armv7.witness.p521arith.twin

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

/-- info: rind.armv7.witness.p521arith.sliced witnesses rind.armv7.P521.sliced_multiply_spec; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.P521.sliced_multiply_spec using rind.armv7.witness.p521arith.sliced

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

/-- info: rind.armv7.witness.p521arith.demont witnesses rind.armv7.P521.scalar_demont_spec; outside facts: [] -/
#guard_msgs in
#check_witness rind.armv7.P521.scalar_demont_spec using rind.armv7.witness.p521arith.demont

/-- info: 'rind.armv7.P521.scalar_demont_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.armv7.P521.scalar_demont_spec

/-- info: rind.witness.noArguments witnesses rind.armv7.p521_oid_spec; outside facts: [] -/
#guard_msgs in
#check_witness rind.armv7.p521_oid_spec using rind.witness.noArguments

/-- info: 'rind.armv7.p521_oid_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.armv7.p521_oid_spec

/-- info: rind.armv7.witness.p521AgreeRaw witnesses rind.armv7.p521_agree; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p521_agree using rind.armv7.witness.p521AgreeRaw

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

/-- info: rind.armv7.witness.p521AgreeOther witnesses rind.armv7.p521_agree_other; outside facts: [] -/
#guard_msgs in
#check_witness rind.armv7.p521_agree_other using rind.armv7.witness.p521AgreeOther

/-- info: 'rind.armv7.p521_agree_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.armv7.p521_agree_other

/-- info: rind.armv7.witness.p521NewAgree witnesses rind.armv7.p521_new_agree; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs in
#check_witness rind.armv7.p521_new_agree using rind.armv7.witness.p521NewAgree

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
#guard_msgs in
#print axioms rind.armv7.p521_new_agree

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

/-- info: rind.armv7.witness.p521Secret witnesses rind.armv7.p521_shared_secret; outside facts: [] -/
#guard_msgs in
#check_witness rind.armv7.p521_shared_secret using rind.armv7.witness.p521Secret

/-- info: 'rind.armv7.p521_shared_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.armv7.p521_shared_secret

/-- info: rind.armv7.witness.p521Generate witnesses rind.armv7.p521_generate; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
     ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 66#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p521_generate using rind.armv7.witness.p521Generate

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

/-- info: rind.armv7.witness.load witnesses rind.armv7.p521_from_scalar; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p521_from_scalar using rind.armv7.witness.load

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

/-- info: rind.armv7.witness.load witnesses rind.armv7.p521_from_pkcs8; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p521_from_pkcs8 using rind.armv7.witness.load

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

/-- info: rind.armv7.witness.load witnesses rind.armv7.p521_from_sec1; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p521_from_sec1 using rind.armv7.witness.load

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

/-- info: rind.armv7.witness.p521Public witnesses rind.armv7.p521_public_key; outside facts: [] -/
#guard_msgs in
#check_witness rind.armv7.p521_public_key using rind.armv7.witness.p521Public

/-- info: 'rind.armv7.p521_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.armv7.p521_public_key

/-- info: rind.armv7.witness.p521EcdsaGenerate witnesses rind.armv7.p521_ecdsa_generate; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok (),
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 66#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p521_ecdsa_generate using rind.armv7.witness.p521EcdsaGenerate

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

/-- info: rind.armv7.witness.ecdsaFromScalar witnesses rind.armv7.p521_ecdsa_from_scalar_and_public_key; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p521_ecdsa_from_scalar_and_public_key using rind.armv7.witness.ecdsaFromScalar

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

/-- info: rind.armv7.witness.ecdsaLoad witnesses rind.armv7.p521_ecdsa_from_pkcs8; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p521_ecdsa_from_pkcs8 using rind.armv7.witness.ecdsaLoad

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

/-- info: rind.armv7.witness.ecdsaLoad witnesses rind.armv7.p521_ecdsa_from_sec1; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok ()] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p521_ecdsa_from_sec1 using rind.armv7.witness.ecdsaLoad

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

/-- info: rind.armv7.witness.p521Sign witnesses rind.armv7.p521_ecdsa_sign; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ o, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o,
 ∃ p, getrandom.fillBorrowed (Aeneas.Std.Array.repeat 16#usize 0#u8).to_slice = Aeneas.Std.Result.ok p] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p521_ecdsa_sign using rind.armv7.witness.p521Sign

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

/-- info: rind.armv7.witness.p521EcdsaPublic witnesses rind.armv7.p521_ecdsa_key_pair_public_key; outside facts: [] -/
#guard_msgs in
#check_witness rind.armv7.p521_ecdsa_key_pair_public_key using rind.armv7.witness.p521EcdsaPublic

/-- info: 'rind.armv7.p521_ecdsa_key_pair_public_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.armv7.p521_ecdsa_key_pair_public_key

/-- info: rind.armv7.witness.p521Verify witnesses rind.armv7.p521_ecdsa_key_pair_verify; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ o, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p521_ecdsa_key_pair_verify using rind.armv7.witness.p521Verify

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

/-- info: rind.armv7.witness.p521Sha384Safe witnesses rind.armv7.p521_ecdsa_from_uncompressed; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ o, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p521_ecdsa_from_uncompressed using rind.armv7.witness.p521Sha384Safe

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

/-- info: rind.armv7.witness.p521Sha384Safe witnesses rind.armv7.p521_ecdsa_from_uncompressed_asn1; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ o, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p521_ecdsa_from_uncompressed_asn1 using rind.armv7.witness.p521Sha384Safe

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

/-- info: rind.armv7.witness.p521Sha384Safe witnesses rind.armv7.p521_ecdsa_public_key_new; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ o, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p521_ecdsa_public_key_new using rind.armv7.witness.p521Sha384Safe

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

/-- info: rind.armv7.witness.p521Sha384Safe witnesses rind.armv7.p521_ecdsa_public_key_new_uncompressed; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ o, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs in
#check_witness rind.armv7.p521_ecdsa_public_key_new_uncompressed using rind.armv7.witness.p521Sha384Safe

/-- info: 'rind.armv7.p521_ecdsa_public_key_new_uncompressed' depends on axioms: [propext,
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
#print axioms rind.armv7.p521_ecdsa_public_key_new_uncompressed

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

/-- info: rind.armv7.witness.p521Sha384Safe witnesses rind.armv7.p521_ecdsa_public_key_new_asn1; outside facts: [(∃ e,
     rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   ∃ e, rind.armv7.low.entry.Entry.new_public = Aeneas.Std.Result.ok e,
 (∃ e, rind.armv7.low.entry.Entry.new_secret = Aeneas.Std.Result.ok e) ∧
   rind.armv7.low.entry.Entry.assert_held = Aeneas.Std.Result.ok () ∧
     ∃ o, rind.armv7.low.arm.cpu.HaveNeon.check = Aeneas.Std.Result.ok o] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.armv7.p521_ecdsa_public_key_new_asn1 using rind.armv7.witness.p521Sha384Safe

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
