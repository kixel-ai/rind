module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.HypothesisWitness
public import Rind.Curve448Base
public import Rind.X86_64.Ed448Keys
public import Rind.X86_64.Curve448Ifma
public import Rind.X86_64.X448Comb
public import Rind.SpecTest.Ed448
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec rind.curve448_group
namespace rind.x86_64.curve448.witness
open Ifma Points

private abbrev zero := Array.repeat 8#usize 0#u64
private theorem loose : FeLoose zero := by intro i hi; interval_cases i <;> decide

theorem mul : hypotheses_of% Field.openssl_mul_spec := ⟨zero, zero, loose, loose, trivial⟩
theorem square : hypotheses_of% Field.openssl_square_spec := ⟨zero, loose, trivial⟩

theorem unpack : hypotheses_of% fe8_to_limbs10_spec :=
  ⟨zero, by intro i hi; interval_cases i <;> decide, trivial⟩

theorem pack : hypotheses_of% limbs10_to_fe8_spec :=
  ⟨Array.repeat 10#usize 0#u64, by intro i hi; interval_cases i <;> decide, trivial⟩

private abbrev lane : Lane10 := fun _ => 0
private theorem tight : Lane10Tight lane := by unfold Lane10Tight; decide
private theorem bound (k : Nat) : Lane10Bound k lane := fun _ => Nat.zero_le _

theorem mul10 : hypotheses_of% fe10_mul_model_spec := ⟨lane, lane, bound 6, bound 6, trivial⟩
theorem sq10 : hypotheses_of% fe10_sq_model_spec := ⟨lane, bound 2, trivial⟩

theorem double : hypotheses_of% tw4_double_model_spec :=
  ⟨lane, lane, lane, lane, tight, tight, tight, trivial⟩

theorem add : hypotheses_of% tw4_add_niels_model_spec :=
  ⟨lane, lane, lane, lane, lane, lane, lane, lane, tight, tight, tight, tight,
    bound 4, bound 4, bound 4, bound 4, trivial⟩

theorem neg : hypotheses_of% tw4_neg_niels_model_spec :=
  ⟨lane, lane, lane, lane, tight, tight, tight, tight, trivial⟩

private abbrev bytes := Array.repeat 57#usize 0#u8
private abbrev scalar := Array.repeat 56#usize 0#u8
private theorem reduced : leNat scalar.val < n448 := by decide +kernel

theorem x448Base : hypotheses_of% x448_base := ⟨0, trivial⟩

theorem decode : hypotheses_of% ed448_decode_public_key_spec := ⟨bytes, trivial⟩
theorem base : hypotheses_of% ed448_base_mul_compress_spec := ⟨bytes, scalar, reduced, trivial⟩
theorem pair : hypotheses_of% ed448_base_mul_keypair_spec := ⟨scalar, reduced, trivial⟩

/-- The encoding of `2^447`, the clamped zero scalar. -/
private abbrev clamped := scalar.set 55#usize 128#u8
private theorem clampedZero : leNat clamped.val = curve448Clamp 0 := by decide +kernel

theorem x448Base : hypotheses_of% rfcx448_base := ⟨0, trivial⟩
theorem x448BaseClamped : hypotheses_of% rfcx448_base_clamped :=
  ⟨4 * n448, curve448Clamp_four_n448, trivial⟩
theorem x448Comb : hypotheses_of% comb_x448_public_spec := ⟨clamped, 0, clampedZero, trivial⟩

private theorem identityPoint : ∃ p, TwRepr p 0 := by
  obtain ⟨e, he⟩ := WP.spec_exists extRepr_IDENTITY
  exact WP.spec_exists (ExtensiblePoint.to_twisted_spec e 0 he)

theorem verifyPoint : hypotheses_of% ed448_verify_vartime_spec := by
  obtain ⟨p, hp⟩ := identityPoint
  exact ⟨p, 0, hp, bytes, scalar, scalar, reduced, reduced, trivial⟩

/-- Instantiate all three opaque dispatches with their portable implementations. -/
def Portable : Prop :=
  low.x86_64.curve448_ifma.ed448_base_mul_compress = low.generic.curve448.ed448_base_mul_compress ∧
  low.x86_64.curve448_ifma.ed448_base_mul_keypair = low.generic.curve448.ed448_base_mul_keypair ∧
  low.x86_64.curve448_ifma.ed448_verify_vartime = low.generic.curve448.ed448_verify_vartime

theorem dispatch (h : Portable) : hypotheses_of% IfmaDispatchValid_of_portable :=
  ⟨h.1, h.2.1, h.2.2, trivial⟩

theorem valid (h : Portable) : IfmaDispatchValid :=
  IfmaDispatchValid_of_portable h.1 h.2.1 h.2.2

theorem pkcs8 (h : Portable) : hypotheses_of% ed448_pkcs8_panic_free := ⟨valid h, bytes.to_slice, trivial⟩

theorem fromSeed (h : Portable) : hypotheses_of% SigningKey.from_seed_spec := ⟨valid h, bytes, trivial⟩

theorem sign (h : Portable) : hypotheses_of% SigningKey.sign_spec := by
  obtain ⟨sk, hs⟩ := WP.spec_exists (SigningKey.from_seed_spec (valid h) bytes)
  exact ⟨valid h, sk, bytes, hs, bytes.to_slice, trivial⟩

theorem wrongLength : hypotheses_of% ed448_verify_wrong_length :=
  ⟨⟨bytes, ⟨zero, zero, zero, zero⟩⟩, bytes.to_slice, bytes.to_slice, by decide, trivial⟩

theorem fromBytes : hypotheses_of% VerifyingKey.from_bytes_spec := ⟨bytes.to_slice, trivial⟩

theorem verify (h : Portable) : hypotheses_of% VerifyingKey.verify_spec := by
  obtain ⟨p, hp⟩ := identityPoint
  exact ⟨valid h, { point := p, bytes }, 0, hp, Array.repeat 114#usize 0#u8, bytes.to_slice, trivial⟩

theorem decodeC : hypotheses_of% ed448DecodeC_spec := ⟨1, trivial⟩
theorem publicKeyC : hypotheses_of% ed448PublicKeyC_eq := ⟨bytes.val, trivial⟩
theorem signC : hypotheses_of% ed448SignC_eq := ⟨bytes.val, [], trivial⟩

private theorem onCurve : ed448OnCurve ed448Id := by unfold ed448OnCurve; decide

theorem verifiesC : hypotheses_of% ed448VerifiesC_iff := ⟨ed448Id, onCurve, [], [], [], trivial⟩
theorem smallOrderC : hypotheses_of% ed448IsSmallOrderC_iff := ⟨ed448Id, onCurve, trivial⟩

end rind.x86_64.curve448.witness
