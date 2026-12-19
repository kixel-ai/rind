module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Curve448Field
public import Rind.X86_64.Curve448Points
public import Rind.X86_64.Curve448Ifma
public import Rind.X86_64.X448Comb
public import Rind.SpecTest.Ed448
import Rind.HypothesisWitness
import Rind.X86_64.Generated.CompareFixed
import Rind.X86_64.Generated.CompareBytes
import Rind.X86_64.Curve448Witnesses
import all Rind.X86_64.Curve448.FunsExternal
@[expose] public section
set_option rind.requireWitness true

/-!
The Curve448 / Ed448 specification, the X448 ladder's agreement with the
Edwards group in `Rind.Curve448Ladder`, `low::p448::openssl::{mul, square}` Karatsuba
field arithmetic, precomputed table verification, AVX-512 IFMA limb-conversion
and kernel models, scalar / half-GCD, mid-level `SigningKey` / `VerifyingKey`
dispatch specs, and executable `SpecTest.Ed448` equivalences use only Lean's
standard axioms (`propext`, `Classical.choice`, `Quot.sound`) — no `sorry`, no
HOL Light axioms, and no `Lean.ofReduceBool`.

The point-operation, decoding, comb-multiplication, and verification proofs in
`Rind.X86_64.Curve448Points` and the comb's X448 public key in
`Rind.X86_64.X448Comb` build on the shared `low::p448` field module and
also use the generated comparison contracts for field equality and the
quote-checked fiat-crypto Coq contracts in
`Rind.X86_64.Curve448Fiat` (`fiat_p448_{add,carry,from_bytes,opp,relax,selectznz,sub,to_bytes}_spec`).

`SigningKey.from_seed_spec`, `SigningKey.sign_spec`, and `VerifyingKey.verify_spec`
take `IfmaDispatchValid`, which `IfmaDispatchValid_of_portable` discharges for
the portable fallback and whose AVX-512 IFMA kernels are modeled and
quote-checked against `rind/src/low/x86_64/curve448_ifma.rs` in
`Rind.X86_64.Curve448Ifma`.
-/

/-- info: rind.x86_64.curve448.witness.x448Base witnesses rind.curve448_group.x448_base; outside facts: [] -/
#guard_msgs in
#check_witness rind.curve448_group.x448_base using rind.x86_64.curve448.witness.x448Base

/-- info: 'rind.curve448_group.x448_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.curve448_group.x448_base

/-- info: rind.witness.noArguments witnesses rind.curve448_group.x448_base_four_order; outside facts: [] -/
#guard_msgs in
#check_witness rind.curve448_group.x448_base_four_order using rind.witness.noArguments

/-- info: 'rind.curve448_group.x448_base_four_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.curve448_group.x448_base_four_order

/-- info: rind.witness.noArguments witnesses rind.spec.p448_prime; outside facts: [] -/
#guard_msgs in
#check_witness rind.spec.p448_prime using rind.witness.noArguments

/-- info: 'rind.spec.p448_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.spec.p448_prime

/-- info: rind.witness.noArguments witnesses rind.spec.n448_prime; outside facts: [] -/
#guard_msgs in
#check_witness rind.spec.n448_prime using rind.witness.noArguments

/-- info: 'rind.spec.n448_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.spec.n448_prime

/-- info: rind.x86_64.curve448.witness.mul witnesses rind.x86_64.curve448.Field.openssl_mul_spec; outside facts: [] -/
#guard_msgs in
#check_witness rind.x86_64.curve448.Field.openssl_mul_spec using rind.x86_64.curve448.witness.mul

/-- info: 'rind.x86_64.curve448.Field.openssl_mul_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Field.openssl_mul_spec

/-- info: rind.x86_64.curve448.witness.square witnesses rind.x86_64.curve448.Field.openssl_square_spec; outside facts: [] -/
#guard_msgs in
#check_witness rind.x86_64.curve448.Field.openssl_square_spec using rind.x86_64.curve448.witness.square

/-- info: 'rind.x86_64.curve448.Field.openssl_square_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Field.openssl_square_spec

/-- info: rind.witness.noArguments witnesses rind.x86_64.curve448.Tables.BASEPOINT_ODD_MULTIPLES_spec; outside facts: [] -/
#guard_msgs in
#check_witness rind.x86_64.curve448.Tables.BASEPOINT_ODD_MULTIPLES_spec using rind.witness.noArguments

/-- info: 'rind.x86_64.curve448.Tables.BASEPOINT_ODD_MULTIPLES_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Tables.BASEPOINT_ODD_MULTIPLES_spec

/-- info: rind.witness.noArguments witnesses rind.x86_64.curve448.Tables.BASEPOINT_223_ODD_MULTIPLES_spec; outside facts: [] -/
#guard_msgs in
#check_witness rind.x86_64.curve448.Tables.BASEPOINT_223_ODD_MULTIPLES_spec using rind.witness.noArguments

/-- info: 'rind.x86_64.curve448.Tables.BASEPOINT_223_ODD_MULTIPLES_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Tables.BASEPOINT_223_ODD_MULTIPLES_spec

/-- info: rind.witness.noArguments witnesses rind.x86_64.curve448.Tables.BASEPOINT_COMB_TABLE_spec; outside facts: [] -/
#guard_msgs in
#check_witness rind.x86_64.curve448.Tables.BASEPOINT_COMB_TABLE_spec using rind.witness.noArguments

/-- info: 'rind.x86_64.curve448.Tables.BASEPOINT_COMB_TABLE_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Tables.BASEPOINT_COMB_TABLE_spec

/-- info: rind.x86_64.curve448.witness.unpack witnesses rind.x86_64.curve448.Ifma.fe8_to_limbs10_spec; outside facts: [] -/
#guard_msgs in
#check_witness rind.x86_64.curve448.Ifma.fe8_to_limbs10_spec using rind.x86_64.curve448.witness.unpack

/-- info: 'rind.x86_64.curve448.Ifma.fe8_to_limbs10_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Ifma.fe8_to_limbs10_spec

/-- info: rind.x86_64.curve448.witness.pack witnesses rind.x86_64.curve448.Ifma.limbs10_to_fe8_spec; outside facts: [] -/
#guard_msgs in
#check_witness rind.x86_64.curve448.Ifma.limbs10_to_fe8_spec using rind.x86_64.curve448.witness.pack

/-- info: 'rind.x86_64.curve448.Ifma.limbs10_to_fe8_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Ifma.limbs10_to_fe8_spec

/-- info: rind.x86_64.curve448.witness.mul10 witnesses rind.x86_64.curve448.Ifma.fe10_mul_model_spec; outside facts: [] -/
#guard_msgs in
#check_witness rind.x86_64.curve448.Ifma.fe10_mul_model_spec using rind.x86_64.curve448.witness.mul10

/-- info: 'rind.x86_64.curve448.Ifma.fe10_mul_model_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Ifma.fe10_mul_model_spec

/-- info: rind.x86_64.curve448.witness.sq10 witnesses rind.x86_64.curve448.Ifma.fe10_sq_model_spec; outside facts: [] -/
#guard_msgs in
#check_witness rind.x86_64.curve448.Ifma.fe10_sq_model_spec using rind.x86_64.curve448.witness.sq10

/-- info: 'rind.x86_64.curve448.Ifma.fe10_sq_model_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Ifma.fe10_sq_model_spec

/-- info: rind.x86_64.curve448.witness.double witnesses rind.x86_64.curve448.Ifma.tw4_double_model_spec; outside facts: [] -/
#guard_msgs in
#check_witness rind.x86_64.curve448.Ifma.tw4_double_model_spec using rind.x86_64.curve448.witness.double

/-- info: 'rind.x86_64.curve448.Ifma.tw4_double_model_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Ifma.tw4_double_model_spec

/-- info: rind.x86_64.curve448.witness.add witnesses rind.x86_64.curve448.Ifma.tw4_add_niels_model_spec; outside facts: [] -/
#guard_msgs in
#check_witness rind.x86_64.curve448.Ifma.tw4_add_niels_model_spec using rind.x86_64.curve448.witness.add

/-- info: 'rind.x86_64.curve448.Ifma.tw4_add_niels_model_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Ifma.tw4_add_niels_model_spec

/-- info: rind.x86_64.curve448.witness.neg witnesses rind.x86_64.curve448.Ifma.tw4_neg_niels_model_spec; outside facts: [] -/
#guard_msgs in
#check_witness rind.x86_64.curve448.Ifma.tw4_neg_niels_model_spec using rind.x86_64.curve448.witness.neg

/-- info: 'rind.x86_64.curve448.Ifma.tw4_neg_niels_model_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Ifma.tw4_neg_niels_model_spec

/-- info: rind.x86_64.curve448.witness.neg witnesses rind.x86_64.curve448.Ifma.tw4_to_projective_niels_model_spec; outside facts: [] -/
#guard_msgs in
#check_witness rind.x86_64.curve448.Ifma.tw4_to_projective_niels_model_spec using rind.x86_64.curve448.witness.neg

/-- info: 'rind.x86_64.curve448.Ifma.tw4_to_projective_niels_model_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Ifma.tw4_to_projective_niels_model_spec

/-- info: rind.x86_64.curve448.witness.decode witnesses rind.x86_64.curve448.Points.ed448_decode_public_key_spec; outside facts: [] -/
#guard_msgs in
#check_witness rind.x86_64.curve448.Points.ed448_decode_public_key_spec using rind.x86_64.curve448.witness.decode

/-- info: 'rind.x86_64.curve448.Points.ed448_decode_public_key_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.x86_64.ct_compare_bytes_generated,
 rind.x86_64.sysv_x86_64_call,
 rind.x86_64.curve448.fiat_p448_add_spec,
 rind.x86_64.curve448.fiat_p448_carry_spec,
 rind.x86_64.curve448.fiat_p448_from_bytes_spec,
 rind.x86_64.curve448.fiat_p448_opp_spec,
 rind.x86_64.curve448.fiat_p448_relax_spec,
 rind.x86_64.curve448.fiat_p448_sub_spec,
 rind.x86_64.curve448.fiat_p448_to_bytes_spec] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Points.ed448_decode_public_key_spec

/-- info: rind.x86_64.curve448.witness.base witnesses rind.x86_64.curve448.Points.ed448_base_mul_compress_spec; outside facts: [] -/
#guard_msgs in
#check_witness rind.x86_64.curve448.Points.ed448_base_mul_compress_spec using rind.x86_64.curve448.witness.base

/-- info: 'rind.x86_64.curve448.Points.ed448_base_mul_compress_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.x86_64.curve448.fiat_p448_add_spec,
 rind.x86_64.curve448.fiat_p448_carry_spec,
 rind.x86_64.curve448.fiat_p448_opp_spec,
 rind.x86_64.curve448.fiat_p448_relax_spec,
 rind.x86_64.curve448.fiat_p448_selectznz_spec,
 rind.x86_64.curve448.fiat_p448_sub_spec,
 rind.x86_64.curve448.fiat_p448_to_bytes_spec] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Points.ed448_base_mul_compress_spec

/-- info: rind.x86_64.curve448.witness.pair witnesses rind.x86_64.curve448.Points.ed448_base_mul_keypair_spec; outside facts: [] -/
#guard_msgs in
#check_witness rind.x86_64.curve448.Points.ed448_base_mul_keypair_spec using rind.x86_64.curve448.witness.pair

/-- info: 'rind.x86_64.curve448.Points.ed448_base_mul_keypair_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.x86_64.curve448.fiat_p448_add_spec,
 rind.x86_64.curve448.fiat_p448_carry_spec,
 rind.x86_64.curve448.fiat_p448_opp_spec,
 rind.x86_64.curve448.fiat_p448_relax_spec,
 rind.x86_64.curve448.fiat_p448_selectznz_spec,
 rind.x86_64.curve448.fiat_p448_sub_spec,
 rind.x86_64.curve448.fiat_p448_to_bytes_spec] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Points.ed448_base_mul_keypair_spec

/-- info: rind.x86_64.curve448.witness.verifyPoint witnesses rind.x86_64.curve448.Points.ed448_verify_vartime_spec; outside facts: [] -/
#guard_msgs in
#check_witness rind.x86_64.curve448.Points.ed448_verify_vartime_spec using rind.x86_64.curve448.witness.verifyPoint

/-- info: 'rind.x86_64.curve448.Points.ed448_verify_vartime_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.x86_64.ct_compare_bytes_generated,
 rind.x86_64.sysv_x86_64_call,
 rind.x86_64.curve448.fiat_p448_add_spec,
 rind.x86_64.curve448.fiat_p448_carry_spec,
 rind.x86_64.curve448.fiat_p448_from_bytes_spec,
 rind.x86_64.curve448.fiat_p448_opp_spec,
 rind.x86_64.curve448.fiat_p448_relax_spec,
 rind.x86_64.curve448.fiat_p448_sub_spec,
 rind.x86_64.curve448.fiat_p448_to_bytes_spec] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Points.ed448_verify_vartime_spec

/-- info: rind.x86_64.curve448.witness.dispatch witnesses rind.x86_64.curve448.Points.IfmaDispatchValid_of_portable; outside facts: [rind.x86_64.curve448.low.x86_64.curve448_ifma.ed448_base_mul_compress =
     rind.x86_64.curve448.low.generic.curve448.ed448_base_mul_compress ∧
   rind.x86_64.curve448.low.x86_64.curve448_ifma.ed448_base_mul_keypair =
       rind.x86_64.curve448.low.generic.curve448.ed448_base_mul_keypair ∧
     rind.x86_64.curve448.low.x86_64.curve448_ifma.ed448_verify_vartime =
       rind.x86_64.curve448.low.generic.curve448.ed448_verify_vartime] -/
#guard_msgs in
#check_witness rind.x86_64.curve448.Points.IfmaDispatchValid_of_portable using rind.x86_64.curve448.witness.dispatch

/-- info: 'rind.x86_64.curve448.Points.IfmaDispatchValid_of_portable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.x86_64.ct_compare_bytes_generated,
 rind.x86_64.sysv_x86_64_call,
 rind.x86_64.curve448.fiat_p448_add_spec,
 rind.x86_64.curve448.fiat_p448_carry_spec,
 rind.x86_64.curve448.fiat_p448_from_bytes_spec,
 rind.x86_64.curve448.fiat_p448_opp_spec,
 rind.x86_64.curve448.fiat_p448_relax_spec,
 rind.x86_64.curve448.fiat_p448_selectznz_spec,
 rind.x86_64.curve448.fiat_p448_sub_spec,
 rind.x86_64.curve448.fiat_p448_to_bytes_spec] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Points.IfmaDispatchValid_of_portable

/-- info: rind.x86_64.curve448.witness.fromSeed witnesses rind.x86_64.curve448.Points.SigningKey.from_seed_spec; outside facts: [rind.x86_64.curve448.low.x86_64.curve448_ifma.ed448_base_mul_compress =
     rind.x86_64.curve448.low.generic.curve448.ed448_base_mul_compress ∧
   rind.x86_64.curve448.low.x86_64.curve448_ifma.ed448_base_mul_keypair =
       rind.x86_64.curve448.low.generic.curve448.ed448_base_mul_keypair ∧
     rind.x86_64.curve448.low.x86_64.curve448_ifma.ed448_verify_vartime =
       rind.x86_64.curve448.low.generic.curve448.ed448_verify_vartime]; additional axioms: [rind.x86_64.ct_compare_bytes_generated,
 rind.x86_64.sysv_x86_64_call,
 rind.x86_64.curve448.fiat_p448_add_spec,
 rind.x86_64.curve448.fiat_p448_carry_spec,
 rind.x86_64.curve448.fiat_p448_from_bytes_spec,
 rind.x86_64.curve448.fiat_p448_opp_spec,
 rind.x86_64.curve448.fiat_p448_relax_spec,
 rind.x86_64.curve448.fiat_p448_selectznz_spec,
 rind.x86_64.curve448.fiat_p448_sub_spec,
 rind.x86_64.curve448.fiat_p448_to_bytes_spec] -/
#guard_msgs in
#check_witness rind.x86_64.curve448.Points.SigningKey.from_seed_spec using rind.x86_64.curve448.witness.fromSeed with [
  rind.x86_64.ct_compare_bytes_generated,
  rind.x86_64.curve448.fiat_p448_add_spec,
  rind.x86_64.curve448.fiat_p448_carry_spec,
  rind.x86_64.curve448.fiat_p448_from_bytes_spec,
  rind.x86_64.curve448.fiat_p448_opp_spec,
  rind.x86_64.curve448.fiat_p448_relax_spec,
  rind.x86_64.curve448.fiat_p448_selectznz_spec,
  rind.x86_64.curve448.fiat_p448_sub_spec,
  rind.x86_64.curve448.fiat_p448_to_bytes_spec,
  rind.x86_64.sysv_x86_64_call]

/-- info: 'rind.x86_64.curve448.Points.SigningKey.from_seed_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Points.SigningKey.from_seed_spec

/-- info: rind.x86_64.curve448.witness.pkcs8 witnesses rind.x86_64.curve448.ed448_pkcs8_panic_free; outside facts: [rind.x86_64.curve448.low.x86_64.curve448_ifma.ed448_base_mul_compress =
     rind.x86_64.curve448.low.generic.curve448.ed448_base_mul_compress ∧
   rind.x86_64.curve448.low.x86_64.curve448_ifma.ed448_base_mul_keypair =
       rind.x86_64.curve448.low.generic.curve448.ed448_base_mul_keypair ∧
     rind.x86_64.curve448.low.x86_64.curve448_ifma.ed448_verify_vartime =
       rind.x86_64.curve448.low.generic.curve448.ed448_verify_vartime]; additional axioms: [rind.x86_64.ct_compare_bytes_generated,
 rind.x86_64.sysv_x86_64_call,
 rind.x86_64.curve448.fiat_p448_add_spec,
 rind.x86_64.curve448.fiat_p448_carry_spec,
 rind.x86_64.curve448.fiat_p448_from_bytes_spec,
 rind.x86_64.curve448.fiat_p448_opp_spec,
 rind.x86_64.curve448.fiat_p448_relax_spec,
 rind.x86_64.curve448.fiat_p448_selectznz_spec,
 rind.x86_64.curve448.fiat_p448_sub_spec,
 rind.x86_64.curve448.fiat_p448_to_bytes_spec] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.x86_64.curve448.ed448_pkcs8_panic_free using rind.x86_64.curve448.witness.pkcs8 with [
  rind.x86_64.ct_compare_bytes_generated,
  rind.x86_64.curve448.fiat_p448_add_spec,
  rind.x86_64.curve448.fiat_p448_carry_spec,
  rind.x86_64.curve448.fiat_p448_from_bytes_spec,
  rind.x86_64.curve448.fiat_p448_opp_spec,
  rind.x86_64.curve448.fiat_p448_relax_spec,
  rind.x86_64.curve448.fiat_p448_selectznz_spec,
  rind.x86_64.curve448.fiat_p448_sub_spec,
  rind.x86_64.curve448.fiat_p448_to_bytes_spec,
  rind.x86_64.sysv_x86_64_call]

/-- info: 'rind.x86_64.curve448.ed448_pkcs8_panic_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rind.x86_64.curve448.ed448_pkcs8_panic_free

/-- info: rind.x86_64.curve448.witness.pkcs8 witnesses rind.x86_64.curve448.ed448_spki_panic_free; outside facts: [rind.x86_64.curve448.low.x86_64.curve448_ifma.ed448_base_mul_compress =
     rind.x86_64.curve448.low.generic.curve448.ed448_base_mul_compress ∧
   rind.x86_64.curve448.low.x86_64.curve448_ifma.ed448_base_mul_keypair =
       rind.x86_64.curve448.low.generic.curve448.ed448_base_mul_keypair ∧
     rind.x86_64.curve448.low.x86_64.curve448_ifma.ed448_verify_vartime =
       rind.x86_64.curve448.low.generic.curve448.ed448_verify_vartime]; additional axioms: [rind.x86_64.curve448.fiat_p448_selectznz_spec] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.x86_64.curve448.ed448_spki_panic_free using rind.x86_64.curve448.witness.pkcs8 with [rind.x86_64.curve448.fiat_p448_selectznz_spec]

/-- info: 'rind.x86_64.curve448.ed448_spki_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.x86_64.ct_compare_bytes_generated,
 rind.x86_64.sysv_x86_64_call,
 rind.x86_64.curve448.fiat_p448_add_spec,
 rind.x86_64.curve448.fiat_p448_carry_spec,
 rind.x86_64.curve448.fiat_p448_from_bytes_spec,
 rind.x86_64.curve448.fiat_p448_opp_spec,
 rind.x86_64.curve448.fiat_p448_relax_spec,
 rind.x86_64.curve448.fiat_p448_sub_spec,
 rind.x86_64.curve448.fiat_p448_to_bytes_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms rind.x86_64.curve448.ed448_spki_panic_free

/-- info: rind.x86_64.curve448.witness.wrongLength witnesses rind.x86_64.curve448.ed448_verify_wrong_length; outside facts: [] -/
#guard_msgs in
#check_witness rind.x86_64.curve448.ed448_verify_wrong_length using rind.x86_64.curve448.witness.wrongLength

/-- info: 'rind.x86_64.curve448.ed448_verify_wrong_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.ed448_verify_wrong_length

/-- info: rind.x86_64.curve448.witness.pkcs8 witnesses rind.x86_64.curve448.ed448_verify_panic_free; outside facts: [rind.x86_64.curve448.low.x86_64.curve448_ifma.ed448_base_mul_compress =
     rind.x86_64.curve448.low.generic.curve448.ed448_base_mul_compress ∧
   rind.x86_64.curve448.low.x86_64.curve448_ifma.ed448_base_mul_keypair =
       rind.x86_64.curve448.low.generic.curve448.ed448_base_mul_keypair ∧
     rind.x86_64.curve448.low.x86_64.curve448_ifma.ed448_verify_vartime =
       rind.x86_64.curve448.low.generic.curve448.ed448_verify_vartime]; additional axioms: [rind.x86_64.curve448.fiat_p448_selectznz_spec] -/
#guard_msgs (whitespace := lax) in
#check_witness rind.x86_64.curve448.ed448_verify_panic_free using rind.x86_64.curve448.witness.pkcs8 with [rind.x86_64.curve448.fiat_p448_selectznz_spec]

/-- info: 'rind.x86_64.curve448.ed448_verify_panic_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.x86_64.ct_compare_bytes_generated,
 rind.x86_64.sysv_x86_64_call,
 rind.x86_64.curve448.fiat_p448_add_spec,
 rind.x86_64.curve448.fiat_p448_carry_spec,
 rind.x86_64.curve448.fiat_p448_from_bytes_spec,
 rind.x86_64.curve448.fiat_p448_opp_spec,
 rind.x86_64.curve448.fiat_p448_relax_spec,
 rind.x86_64.curve448.fiat_p448_sub_spec,
 rind.x86_64.curve448.fiat_p448_to_bytes_spec] -/
#guard_msgs (whitespace := lax) in
#print axioms rind.x86_64.curve448.ed448_verify_panic_free

/-- info: rind.x86_64.curve448.witness.sign witnesses rind.x86_64.curve448.Points.SigningKey.sign_spec; outside facts: [rind.x86_64.curve448.low.x86_64.curve448_ifma.ed448_base_mul_compress =
     rind.x86_64.curve448.low.generic.curve448.ed448_base_mul_compress ∧
   rind.x86_64.curve448.low.x86_64.curve448_ifma.ed448_base_mul_keypair =
       rind.x86_64.curve448.low.generic.curve448.ed448_base_mul_keypair ∧
     rind.x86_64.curve448.low.x86_64.curve448_ifma.ed448_verify_vartime =
       rind.x86_64.curve448.low.generic.curve448.ed448_verify_vartime]; additional axioms: [rind.x86_64.ct_compare_bytes_generated,
 rind.x86_64.sysv_x86_64_call,
 rind.x86_64.curve448.fiat_p448_add_spec,
 rind.x86_64.curve448.fiat_p448_carry_spec,
 rind.x86_64.curve448.fiat_p448_from_bytes_spec,
 rind.x86_64.curve448.fiat_p448_opp_spec,
 rind.x86_64.curve448.fiat_p448_relax_spec,
 rind.x86_64.curve448.fiat_p448_selectznz_spec,
 rind.x86_64.curve448.fiat_p448_sub_spec,
 rind.x86_64.curve448.fiat_p448_to_bytes_spec] -/
#guard_msgs in
#check_witness rind.x86_64.curve448.Points.SigningKey.sign_spec using rind.x86_64.curve448.witness.sign with [
  rind.x86_64.ct_compare_bytes_generated,
  rind.x86_64.curve448.fiat_p448_add_spec,
  rind.x86_64.curve448.fiat_p448_carry_spec,
  rind.x86_64.curve448.fiat_p448_from_bytes_spec,
  rind.x86_64.curve448.fiat_p448_opp_spec,
  rind.x86_64.curve448.fiat_p448_relax_spec,
  rind.x86_64.curve448.fiat_p448_selectznz_spec,
  rind.x86_64.curve448.fiat_p448_sub_spec,
  rind.x86_64.curve448.fiat_p448_to_bytes_spec,
  rind.x86_64.sysv_x86_64_call]

/-- info: 'rind.x86_64.curve448.Points.SigningKey.sign_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Points.SigningKey.sign_spec

/-- info: rind.x86_64.curve448.witness.fromBytes witnesses rind.x86_64.curve448.Points.VerifyingKey.from_bytes_spec; outside facts: [] -/
#guard_msgs in
#check_witness rind.x86_64.curve448.Points.VerifyingKey.from_bytes_spec using rind.x86_64.curve448.witness.fromBytes

/-- info: 'rind.x86_64.curve448.Points.VerifyingKey.from_bytes_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.x86_64.ct_compare_bytes_generated,
 rind.x86_64.sysv_x86_64_call,
 rind.x86_64.curve448.fiat_p448_add_spec,
 rind.x86_64.curve448.fiat_p448_carry_spec,
 rind.x86_64.curve448.fiat_p448_from_bytes_spec,
 rind.x86_64.curve448.fiat_p448_opp_spec,
 rind.x86_64.curve448.fiat_p448_relax_spec,
 rind.x86_64.curve448.fiat_p448_sub_spec,
 rind.x86_64.curve448.fiat_p448_to_bytes_spec] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Points.VerifyingKey.from_bytes_spec

/-- info: rind.x86_64.curve448.witness.verify witnesses rind.x86_64.curve448.Points.VerifyingKey.verify_spec; outside facts: [rind.x86_64.curve448.low.x86_64.curve448_ifma.ed448_base_mul_compress =
     rind.x86_64.curve448.low.generic.curve448.ed448_base_mul_compress ∧
   rind.x86_64.curve448.low.x86_64.curve448_ifma.ed448_base_mul_keypair =
       rind.x86_64.curve448.low.generic.curve448.ed448_base_mul_keypair ∧
     rind.x86_64.curve448.low.x86_64.curve448_ifma.ed448_verify_vartime =
       rind.x86_64.curve448.low.generic.curve448.ed448_verify_vartime]; additional axioms: [rind.x86_64.ct_compare_bytes_generated,
 rind.x86_64.sysv_x86_64_call,
 rind.x86_64.curve448.fiat_p448_add_spec,
 rind.x86_64.curve448.fiat_p448_carry_spec,
 rind.x86_64.curve448.fiat_p448_from_bytes_spec,
 rind.x86_64.curve448.fiat_p448_opp_spec,
 rind.x86_64.curve448.fiat_p448_relax_spec,
 rind.x86_64.curve448.fiat_p448_selectznz_spec,
 rind.x86_64.curve448.fiat_p448_sub_spec,
 rind.x86_64.curve448.fiat_p448_to_bytes_spec] -/
#guard_msgs in
#check_witness rind.x86_64.curve448.Points.VerifyingKey.verify_spec using rind.x86_64.curve448.witness.verify with [
  rind.x86_64.ct_compare_bytes_generated,
  rind.x86_64.curve448.fiat_p448_add_spec,
  rind.x86_64.curve448.fiat_p448_carry_spec,
  rind.x86_64.curve448.fiat_p448_from_bytes_spec,
  rind.x86_64.curve448.fiat_p448_opp_spec,
  rind.x86_64.curve448.fiat_p448_relax_spec,
  rind.x86_64.curve448.fiat_p448_selectznz_spec,
  rind.x86_64.curve448.fiat_p448_sub_spec,
  rind.x86_64.curve448.fiat_p448_to_bytes_spec,
  rind.x86_64.sysv_x86_64_call]

/-- info: 'rind.x86_64.curve448.Points.VerifyingKey.verify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Points.VerifyingKey.verify_spec

/-- info: rind.x86_64.curve448.witness.decodeC witnesses rind.spec.ed448DecodeC_spec; outside facts: [] -/
#guard_msgs in
#check_witness rind.spec.ed448DecodeC_spec using rind.x86_64.curve448.witness.decodeC

/-- info: 'rind.spec.ed448DecodeC_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.spec.ed448DecodeC_spec

/-- info: rind.x86_64.curve448.witness.publicKeyC witnesses rind.spec.ed448PublicKeyC_eq; outside facts: [] -/
#guard_msgs in
#check_witness rind.spec.ed448PublicKeyC_eq using rind.x86_64.curve448.witness.publicKeyC

/-- info: 'rind.spec.ed448PublicKeyC_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.spec.ed448PublicKeyC_eq

/-- info: rind.x86_64.curve448.witness.signC witnesses rind.spec.ed448SignC_eq; outside facts: [] -/
#guard_msgs in
#check_witness rind.spec.ed448SignC_eq using rind.x86_64.curve448.witness.signC

/-- info: 'rind.spec.ed448SignC_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.spec.ed448SignC_eq

/-- info: rind.x86_64.curve448.witness.verifiesC witnesses rind.spec.ed448VerifiesC_iff; outside facts: [] -/
#guard_msgs in
#check_witness rind.spec.ed448VerifiesC_iff using rind.x86_64.curve448.witness.verifiesC

/-- info: 'rind.spec.ed448VerifiesC_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.spec.ed448VerifiesC_iff

/-- info: rind.x86_64.curve448.witness.smallOrderC witnesses rind.spec.ed448IsSmallOrderC_iff; outside facts: [] -/
#guard_msgs in
#check_witness rind.spec.ed448IsSmallOrderC_iff using rind.x86_64.curve448.witness.smallOrderC

/-- info: 'rind.spec.ed448IsSmallOrderC_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.spec.ed448IsSmallOrderC_iff

/-- info: rind.x86_64.curve448.witness.x448Base witnesses rind.curve448_group.rfcx448_base; outside facts: [] -/
#guard_msgs in
#check_witness rind.curve448_group.rfcx448_base using rind.x86_64.curve448.witness.x448Base

/-- info: 'rind.curve448_group.rfcx448_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.curve448_group.rfcx448_base

/-- info: rind.x86_64.curve448.witness.x448BaseClamped witnesses rind.curve448_group.rfcx448_base_clamped; outside facts: [] -/
#guard_msgs in
#check_witness rind.curve448_group.rfcx448_base_clamped using rind.x86_64.curve448.witness.x448BaseClamped

/-- info: 'rind.curve448_group.rfcx448_base_clamped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.curve448_group.rfcx448_base_clamped

/-- info: rind.witness.noArguments witnesses rind.curve448_group.rfcx448_base_four_n448; outside facts: [] -/
#guard_msgs in
#check_witness rind.curve448_group.rfcx448_base_four_n448 using rind.witness.noArguments

/-- info: 'rind.curve448_group.rfcx448_base_four_n448' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.curve448_group.rfcx448_base_four_n448

/-- info: rind.x86_64.curve448.witness.x448Comb witnesses rind.x86_64.curve448.Points.comb_x448_public_spec; outside facts: [] -/
#guard_msgs in
#check_witness rind.x86_64.curve448.Points.comb_x448_public_spec using rind.x86_64.curve448.witness.x448Comb

/-- info: 'rind.x86_64.curve448.Points.comb_x448_public_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.x86_64.curve448.fiat_p448_add_spec,
 rind.x86_64.curve448.fiat_p448_carry_spec,
 rind.x86_64.curve448.fiat_p448_opp_spec,
 rind.x86_64.curve448.fiat_p448_relax_spec,
 rind.x86_64.curve448.fiat_p448_selectznz_spec,
 rind.x86_64.curve448.fiat_p448_sub_spec,
 rind.x86_64.curve448.fiat_p448_to_bytes_spec] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Points.comb_x448_public_spec
