module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Curve448Field
public import Rind.X86_64.Curve448Points
public import Rind.X86_64.Curve448Ifma
public import Rind.SpecTest.Ed448
@[expose] public section

/-!
The Curve448 / Ed448 specification, `low::p448::openssl::{mul, square}` Karatsuba
field arithmetic, precomputed table verification, AVX-512 IFMA limb-conversion
and kernel models, scalar / half-GCD, mid-level `SigningKey` / `VerifyingKey`
dispatch specs, and executable `SpecTest.Ed448` equivalences use only Lean's
standard axioms (`propext`, `Classical.choice`, `Quot.sound`) — no `sorry`, no
HOL Light axioms, and no `Lean.ofReduceBool`.

The point-operation, decoding, comb-multiplication, and verification proofs in
`Rind.X86_64.Curve448Points` build on the shared `low::p448` field module and
additionally depend only on the quote-checked fiat-crypto Coq contracts in
`Rind.X86_64.Curve448Fiat` (`fiat_p448_{add,carry,from_bytes,opp,relax,selectznz,sub,to_bytes}_spec`).

`SigningKey.from_seed_spec`, `SigningKey.sign_spec`, and `VerifyingKey.verify_spec`
take `IfmaDispatchValid`, which `IfmaDispatchValid_of_portable` discharges for
the portable fallback and whose AVX-512 IFMA kernels are modeled and
quote-checked against `rind/src/low/x86_64/curve448_ifma.rs` in
`Rind.X86_64.Curve448Ifma`.
-/

/-- info: 'rind.spec.p448_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.spec.p448_prime

/-- info: 'rind.spec.n448_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.spec.n448_prime

/-- info: 'rind.x86_64.curve448.Field.openssl_mul_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Field.openssl_mul_spec

/-- info: 'rind.x86_64.curve448.Field.openssl_square_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Field.openssl_square_spec

/-- info: 'rind.x86_64.curve448.Tables.BASEPOINT_ODD_MULTIPLES_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Tables.BASEPOINT_ODD_MULTIPLES_spec

/-- info: 'rind.x86_64.curve448.Tables.BASEPOINT_223_ODD_MULTIPLES_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Tables.BASEPOINT_223_ODD_MULTIPLES_spec

/-- info: 'rind.x86_64.curve448.Tables.BASEPOINT_COMB_TABLE_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Tables.BASEPOINT_COMB_TABLE_spec

/-- info: 'rind.x86_64.curve448.Ifma.fe8_to_limbs10_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Ifma.fe8_to_limbs10_spec

/-- info: 'rind.x86_64.curve448.Ifma.limbs10_to_fe8_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Ifma.limbs10_to_fe8_spec

/-- info: 'rind.x86_64.curve448.Ifma.fe10_mul_model_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Ifma.fe10_mul_model_spec

/-- info: 'rind.x86_64.curve448.Ifma.fe10_sq_model_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Ifma.fe10_sq_model_spec

/-- info: 'rind.x86_64.curve448.Ifma.tw4_double_model_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Ifma.tw4_double_model_spec

/-- info: 'rind.x86_64.curve448.Ifma.tw4_add_niels_model_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Ifma.tw4_add_niels_model_spec

/-- info: 'rind.x86_64.curve448.Ifma.tw4_neg_niels_model_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Ifma.tw4_neg_niels_model_spec

/-- info: 'rind.x86_64.curve448.Ifma.tw4_to_projective_niels_model_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Ifma.tw4_to_projective_niels_model_spec

/-- info: 'rind.x86_64.curve448.Points.ed448_decode_public_key_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.x86_64.curve448.fiat_p448_add_spec,
 rind.x86_64.curve448.fiat_p448_carry_spec,
 rind.x86_64.curve448.fiat_p448_from_bytes_spec,
 rind.x86_64.curve448.fiat_p448_opp_spec,
 rind.x86_64.curve448.fiat_p448_relax_spec,
 rind.x86_64.curve448.fiat_p448_sub_spec,
 rind.x86_64.curve448.fiat_p448_to_bytes_spec] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Points.ed448_decode_public_key_spec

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

/-- info: 'rind.x86_64.curve448.Points.ed448_verify_vartime_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.x86_64.curve448.fiat_p448_add_spec,
 rind.x86_64.curve448.fiat_p448_carry_spec,
 rind.x86_64.curve448.fiat_p448_from_bytes_spec,
 rind.x86_64.curve448.fiat_p448_opp_spec,
 rind.x86_64.curve448.fiat_p448_relax_spec,
 rind.x86_64.curve448.fiat_p448_sub_spec,
 rind.x86_64.curve448.fiat_p448_to_bytes_spec] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Points.ed448_verify_vartime_spec

/-- info: 'rind.x86_64.curve448.Points.IfmaDispatchValid_of_portable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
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

/-- info: 'rind.x86_64.curve448.Points.SigningKey.from_seed_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Points.SigningKey.from_seed_spec

/-- info: 'rind.x86_64.curve448.Points.SigningKey.sign_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Points.SigningKey.sign_spec

/-- info: 'rind.x86_64.curve448.Points.VerifyingKey.from_bytes_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 rind.x86_64.curve448.fiat_p448_add_spec,
 rind.x86_64.curve448.fiat_p448_carry_spec,
 rind.x86_64.curve448.fiat_p448_from_bytes_spec,
 rind.x86_64.curve448.fiat_p448_opp_spec,
 rind.x86_64.curve448.fiat_p448_relax_spec,
 rind.x86_64.curve448.fiat_p448_sub_spec,
 rind.x86_64.curve448.fiat_p448_to_bytes_spec] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Points.VerifyingKey.from_bytes_spec

/-- info: 'rind.x86_64.curve448.Points.VerifyingKey.verify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.curve448.Points.VerifyingKey.verify_spec

/-- info: 'rind.spec.ed448DecodeC_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.spec.ed448DecodeC_spec

/-- info: 'rind.spec.ed448PublicKeyC_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.spec.ed448PublicKeyC_eq

/-- info: 'rind.spec.ed448SignC_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.spec.ed448SignC_eq

/-- info: 'rind.spec.ed448VerifiesC_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.spec.ed448VerifiesC_iff

/-- info: 'rind.spec.ed448IsSmallOrderC_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.spec.ed448IsSmallOrderC_iff
